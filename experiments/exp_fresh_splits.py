"""Robustness on fresh splits. Usage: exp_fresh_splits.py run|safe DATASET SEED | summarize
Random splits 5-24 of the same data. Nothing was chosen or tuned on them (0-4 are the splits of the main tables; the certificate-coverage
test also visits some of 5-24, for the two TF-IDF detectors). Losses are exact, in % of T=200.
Also: the asymptotic policy of Theorem 1 (LawODE) against the exact finite game (Law); three ways to place 'no false alarm in the
calibration sample' on the ROC curve; and a fine grid of attack rates for the stateless attacker instead of the 14 rates of the tables.
  conformal  false-check rate (k+1)/(n0+1), the paper's choice    raw  k/n0, run at the threshold that attains it
  dropped    k/n0, but the point with no false alarm is run as 'never check' (a planning/execution mismatch, kept for comparison)
  safe:  the capped buffer-blind rule ('safe advice', eps fixed at .1 and .5 beforehand) on the same fresh splits of the four agent settings"""
import json, sys, warnings
from pathlib import Path
import numpy as np
from master_law import *
from silent_law import silent_dp
O = Path(__file__).parent/'outputs'; T = 200; BS = (5, 10, 20, 40); MS = (1, 2)
DATA = ('deepset_pooled', 'jailbreak_pooled', 'neural_pooled', 'llm_monitor', 'same', 'new_agent', 'new_attack')

def split(name, seed):
    if name.endswith('_pooled'): from exp_detector_audit import scores; return scores(name, seed)[:4]
    from exp_agent_runs import agent_data, llm_data; return (llm_data(seed) if name == 'llm_monitor' else agent_data(name, seed))[:4]

def raw_roc(calm, strike, run_it):
    thr = np.concatenate([[np.inf], np.unique(np.r_[calm, strike])[::-1], [-np.inf]]); P0, P1 = (np.array([(s >= t).mean() for t in thr]) for s in (calm, strike))
    roc = concave_roc(np.c_[P0, P1]); ix = np.array([int(np.argmin(abs(P0-q)+abs(P1-f))) for q, f in roc]); ix[-1] = len(thr)-1
    if not run_it: ix[0] = 0
    return roc, thr, ix

def law_table(roc, m, B):
    """False-check rates of the asymptotic policy: q = g(1 - phi_j(b/n)/phi_{j-1}(b/n))."""
    rg, phi = continuum(m, roc); n = np.maximum(np.arange(T+1), 1)[:, None]; r = np.arange(B+1)[None]/n; prev = np.ones_like(r); out = []
    for j in range(m+1): cur = np.interp(r, rg, phi[j], right=0.); y = np.where(prev > 1e-12, 1-cur/np.maximum(prev, 1e-12), 1.); out.append(g_of(roc, np.clip(y, 0, 1))); prev = cur
    return np.array(out)

def worst_stateless(q, h, B, m, G):
    """exp_agent_runs.stateless for G strike rates at once; q, h: [buffer, n, budget]. Returns the worst loss."""
    p = np.geomspace(1/T, 1, G)[:, None]; W = np.zeros((m+1, T+1, G, B+1)); q, h = q.copy(), h.copy(); q[..., 0] = h[..., 0] = 0
    for n in range(1, T+1):
        for j in range(m+1):
            C = n if j == 0 else W[j-1, n-1]; A = W[j, n-1]; S = np.zeros_like(A); S[:, 1:] = A[:, :-1]
            W[j, n] = p*(1-h[j, n])*C + (1-p)*((1-q[j, n])*A + q[j, n]*S)
    return W[m, T, :, B].max()

def run(name, seed):
    sc, yc, se, ye = split(name, seed); calm, strike = sc[yc == 0], sc[yc == 1]; rows = []; n = np.maximum(np.arange(T+1), 1)[:, None]
    for conv in ('conformal', 'raw', 'dropped'):
        roc, thr, ix = calibrated_roc(calm, strike) if conv == 'conformal' else raw_roc(calm, strike, conv == 'raw')
        E0, E1 = (np.array([(s >= t).mean() for t in thr[ix]]) for s in (se[ye == 0], se[ye == 1])); det = lambda q: (np.interp(q, roc[:, 0], E0), np.interp(q, roc[:, 0], E1))
        for m in MS:
            for B in BS:
                V, Q = exact_game(T, B, m, roc); tile = lambda q: np.broadcast_to(q, (m+1, T+1, B+1))
                pol = dict(Law=Q, Blind=tile(Q[0]), Uniform=tile(np.minimum(1, np.arange(B+1)[None]/n)), Fixed=tile(np.full((T+1, B+1), B/T)))
                if conv == 'conformal': pol |= dict(LawODE=law_table(roc, m, B), Silent=tile(silent_dp(T, B, m, roc)[1]))
                row = dict(conv=conv, m=m, B=B, promised=100*V[m, T, B]/T)
                for k, q in pol.items():
                    p = lambda j, i, b, q=q: det(q[j, i]); row[k] = 100*evaluate(p, T, B, m)/T
                    if conv == 'conformal' and B in (10, 20): row[k+'_st14'], row[k+'_st200'] = (100*worst_stateless(*det(q), B, m, G)/T for G in (14, 200))
                if conv == 'conformal': cal = lambda q: (q, f_of(roc, q)); row['ode_cal'] = 100*evaluate(lambda j, i, b, q=pol['LawODE']: cal(q[j, i]), T, B, m)/T
                rows.append(row)
    (O/f'fresh/fresh_{name}_{seed}.json').write_text(json.dumps(dict(name=name, seed=seed, n_cal=[len(calm), len(strike)], n_test=[int((ye == 0).sum()), int((ye == 1).sum())], rows=rows)))

def safe(name, seed):
    from safe_advice import build, value
    sc, yc, se, ye = split(name, seed); roc, thr, ix = calibrated_roc(sc[yc == 0], sc[yc == 1]); rows = []
    E0, E1 = (np.array([(s >= t).mean() for t in thr[ix]]) for s in (se[ye == 0], se[ye == 1])); det = lambda q: (np.interp(q, roc[:, 0], E0), np.interp(q, roc[:, 0], E1))
    for m in MS:
        for B in BS:
            V, Q = exact_game(T, B, m, roc); X = build(V, Q[0], roc, T, B, m); at = [int(np.searchsorted(X[0], e*V[m, T, B]+1e-9, side='right'))-1 for e in (.1, .5)]
            ad = value(*X, det, T, B, m); st = np.max([value(*X, det, T, B, m, p) for p in np.geomspace(1/T, 1, 14)], 0); row = dict(m=m, B=B)
            for e, i in zip(('0.1', '0.5'), at): row[f'safe{e}'] = 100*float(ad[i])/T; row[f'safe{e}_st'] = 100*float(st[i])/T
            for k, q in (('Law', Q), ('Blind', np.broadcast_to(Q[0], Q.shape)), ('Uniform', np.broadcast_to(np.minimum(1, np.arange(B+1)[None]/np.maximum(np.arange(T+1), 1)[:, None]), Q.shape))):
                row[k] = 100*evaluate(lambda j, i, b: det(q[j, i]), T, B, m)/T; row[k+'_st'] = 100*worst_stateless(*det(q), B, m, 14)/T
            rows.append(row)
    (O/f'fresh/fresh_safe_{name}_{seed}.json').write_text(json.dumps(dict(name=name, seed=seed, rows=rows)))

def summarize():
    out = {}; rng = np.random.default_rng(0)
    for name in DATA:
        R = [json.loads((O/f'fresh/fresh_{name}_{s}.json').read_text()) for s in range(5, 25)]; o = out[name] = {}
        A = lambda k, c='conformal', st=False: np.array([[w[k] for w in r['rows'] if w['conv'] == c and (not st or w['B'] in (10, 20))] for r in R])      # [split, cell]
        for c in ('conformal', 'raw', 'dropped'): o[c] = {k: float(A(k, c).mean()) for k in ('Law', 'Blind', 'Uniform', 'Fixed', 'promised')} | {f'cut_vs_{b}': float(100*(1-A('Law', c).mean()/A(b, c).mean())) for b in ('Uniform', 'Fixed', 'Blind')}
        L = A('Law'); i = rng.integers(20, size=(10000, 20))
        for b in ('Uniform', 'Fixed', 'Blind'):
            X = A(b); ps = 100*(1-L.mean(1)/X.mean(1)); bt = 100*(1-L.mean(1)[i].mean(1)/X.mean(1)[i].mean(1))
            o[f'vs_{b}'] = dict(cut=float(100*(1-L.mean()/X.mean())), split_quantiles_10_50_90=np.quantile(ps, [.1, .5, .9]).tolist(), resampling_range_2p5_97p5=np.quantile(bt, [.025, .975]).tolist(), splits_better=int((L.mean(1) < X.mean(1)).sum()), cells_better=int((L < X-1e-9).sum()), cells=L.size)
        o['asymptotic'] = dict(held_out=float(A('LawODE').mean()), exact_held_out=float(L.mean()), on_calibration_roc=float(A('ode_cal').mean()), exact_on_calibration_roc=float(A('promised').mean()), by_budget={B: [float(np.mean([w[k] for r in R for w in r['rows'] if w['conv'] == 'conformal' and w['B'] == B])) for k in ('LawODE', 'Law')] for B in BS})
        o['silent'] = float(A('Silent').mean()); o['stateless_14_vs_200_rates'] = {k: [float(A(f'{k}_st{G}', st=True).mean()) for G in (14, 200)] + [float((A(f'{k}_st200', st=True)-A(f'{k}_st14', st=True)).max())] for k in ('Law', 'Blind', 'Uniform', 'Fixed', 'Silent')}
        v = o['vs_Uniform']; a = o['asymptotic']; s = o['stateless_14_vs_200_rates']
        print(f"{name:17s} law {L.mean():.2f} uniform {A('Uniform').mean():.2f} cut {v['cut']:.1f} [{v['resampling_range_2p5_97p5'][0]:.0f},{v['resampling_range_2p5_97p5'][1]:.0f}] splits {v['splits_better']}/20 cells {v['cells_better']}/{v['cells']} | raw {o['raw']['cut_vs_Uniform']:.1f} dropped {o['dropped']['cut_vs_Uniform']:.1f} | vs fixed {o['vs_Fixed']['cut']:.1f} vs blind {o['vs_Blind']['cut']:.1f} ({o['vs_Blind']['splits_better']}/20) | ODE {a['held_out']:.2f} (cal {a['on_calibration_roc']:.2f} vs exact {a['exact_on_calibration_roc']:.2f}) | stateless law {s['Law'][0]:.2f}->{s['Law'][1]:.2f} max {max(x[2] for x in s.values()):.2f}")
        F = [O/f'fresh/fresh_safe_{name}_{s}.json' for s in range(5, 25)]
        if F[0].exists():
            W = [json.loads(f.read_text())['rows'] for f in F]; G = lambda k: np.array([np.mean([w[k] for w in r]) for r in W]); o['safe'] = {}
            for e in ('0.1', '0.5'):
                L, S, Bl = G('Law_st'), G(f'safe{e}_st'), G('Blind_st'); x = o['safe'][e] = dict(adaptive_cost_over_law_pct=float(100*(G(f'safe{e}').mean()/G('Law').mean()-1)), adaptive_cut_vs_uniform_pct=float(100*(1-G(f'safe{e}').mean()/G('Uniform').mean())),
                    stateless_cut_vs_law_pct=float(100*(1-S.mean()/L.mean())), blind_stateless_cut_vs_law_pct=float(100*(1-Bl.mean()/L.mean())), recovered_pct=float(100*(L.mean()-S.mean())/(L.mean()-Bl.mean())), splits_stateless_better_than_law=int((S < L-1e-9).sum()))
                print('   safe', e, {k: round(v, 1) for k, v in x.items()})
    (O/'fresh_splits.json').write_text(json.dumps(out, indent=1))
    LAB = dict(deepset_pooled='Injection', jailbreak_pooled='Jailbreak', neural_pooled='Injection, neural', llm_monitor='Code monitor', same='Agent, same', new_agent='Agent, new model', new_attack='Agent, new attack')
    f = lambda v: f'{v:.1f}' if v >= 10 else f'{v:.2f}'; tex = ''
    for k, o in out.items():
        u, b = o['vs_Uniform'], o['vs_Blind']; r = u['resampling_range_2p5_97p5']
        tex += ' & '.join([LAB[k], f(o['conformal']['Law']), f(o['conformal']['Uniform']), f(o['conformal']['Blind']), f(o['asymptotic']['held_out']), f"{u['cut']:.0f} ({r[0]:.0f} to {r[1]:.0f})", f"{u['splits_better']}/20", f"{b['cut']:.0f}", f"{b['splits_better']}/20", f"{o['raw']['cut_vs_Uniform']:.0f}", f"{o['dropped']['cut_vs_Uniform']:.0f}"]) + ' \\\\\n'
    (O.parent.parent/'results/table_fresh.tex').write_text(tex + '\\bottomrule\\end{tabular}\n')

if __name__ == '__main__':
    warnings.filterwarnings('ignore'); (O/'fresh').mkdir(exist_ok=True); summarize() if sys.argv[1] == 'summarize' else globals()[sys.argv[1]](sys.argv[2], int(sys.argv[3]))
