"""Why the pacing formula is a poor policy at short horizons, and two ways to repair it.
Usage: exp_policy_gap.py run DATASET SEED | summarize
Policies, all planned on the calibration ROC and evaluated exactly (best-responding adversary) on held-out scores, d = 1:
  Exact      the exact dynamic program ('pacing policy' of the paper), from the same solver as every other experiment
  Formula    q = g(1 - phi_j(r)/phi_{j-1}(r)) at r = b/n, i.e. equation (law) used directly, re-solved at the current state
  Switch2    Formula while b > 2, Exact for b <= 2 (added after seeing the failure of Formula)
  Lookahead  one step of the Bellman recursion with the law's own value as continuation: the q that minimises the right side of
             the recursion when V_j(n,b) is replaced by the lower bound U_j(n-j,b) = (n-j) phi_j(b/(n-j)) of Theorem 2. Nothing to tune, no table.
  Uniform    q = b/n
'deplete' is the loss of Formula against an adversary that never strikes before the budget is gone and then strikes at every step.
Seeds 0-4 were used to develop this script and seeds 5-24 are reported in the paper. Switch2 is exploratory: its threshold was looked at on seeds 5-24 before."""
import json, sys, warnings
from pathlib import Path
import numpy as np
from master_law import calibrated_roc, continuum, exact_game, f_of, g_of
O = Path(__file__).parent/'outputs'; HOR = (100, 200, 400, 800, 1600); SHARE = (.025, .05, .1, .2); M = 2
POL = ('Exact', 'Formula', 'Switch2', 'Lookahead', 'Uniform')

def best_rate(C, A, S, roc):
    """argmin_q max{(1-f(q)) C, (1-q) A + q S} for vectors with S >= A: the two branches cross once, on one ROC segment."""
    q, f = roc[:, 0][:, None], roc[:, 1][:, None]; gap = (1-f)*C - ((1-q)*A + q*S)            # decreasing in q
    k = np.argmax(gap <= 0, 0); i = np.arange(len(C)); lo = np.maximum(k-1, 0); g0, g1 = gap[lo, i], gap[k, i]
    s = np.where(k > 0, g0/np.where(g0-g1 > 0, g0-g1, 1), 0.); return np.where(k > 0, roc[lo, 0]+s*(roc[k, 0]-roc[lo, 0]), 0.)

def tables(roc, T, B):
    """False-check rates [policy, buffer, n, b] and the exact values [buffer, n, b]."""
    rg, phi = continuum(M, roc); b = np.arange(B+1); Q = np.zeros((len(POL), M+1, T+1, B+1)); V, Q[0] = exact_game(T, B, M, roc)
    U = lambda j, n: float(n)*np.ones(B+1) if j < 0 else max(n-j, 0)*np.interp(b/max(n-j, 1), rg, phi[j], right=0.)
    for n in range(1, T+1):
        r = b/n; prev = np.ones(B+1)
        for j in range(M+1):
            cur = np.interp(r, rg, phi[j], right=0.); Q[1, j, n] = g_of(roc, np.clip(np.where(prev > 1e-12, 1-cur/np.maximum(prev, 1e-12), 1.), 0, 1)); prev = cur
            C = np.full(B+1, float(n)) if j == 0 else U(j-1, n-1); A = U(j, n-1); Q[3, j, n, 1:] = best_rate(C[1:], A[1:], A[:-1], roc)
        Q[4, :, n] = np.minimum(r, 1)
    Q[2] = np.where(b <= 2, Q[0], Q[1]); return Q, V

def losses(Q, det, T, B):
    """Exact loss [policy, buffer, n, b] against the best response, and against waiting for an empty budget."""
    W = np.zeros_like(Q); D = np.zeros_like(Q); lev = np.arange(M+1)
    for n in range(1, T+1):
        q, h = det(Q[:, :, n]); q[..., 0] = h[..., 0] = 0; roll = lambda X: np.concatenate([np.zeros_like(X[..., :1]), X[..., :-1]], -1)
        C = np.concatenate([np.full_like(W[:, :1, 0], n), W[:, :-1, n-1]], 1); W[:, :, n] = np.maximum((1-h)*C, (1-q)*W[:, :, n-1]+q*roll(W[:, :, n-1]))
        D[:, :, n] = (1-q)*D[:, :, n-1]+q*roll(D[:, :, n-1]); D[:, :, n, 0] = np.maximum(n-lev, 0)
    return W, D

def rows_for(roc, det):
    T = max(HOR); B = int(round(max(SHARE)*T)); Q, V = tables(roc, T, B); W, D = losses(Q, det, T, B); out = []
    for t in HOR:
        for s in SHARE:
            i = int(round(s*t))
            if i < 1 or abs(i-s*t) > 1e-9: continue
            for m in (1, 2): out.append(dict(T=t, B=i, share=s, m=m, promised=100*V[m, t, i]/t, deplete=100*D[1, m, t, i]/t, deplete_exact=100*D[0, m, t, i]/t, **{p: 100*W[k, m, t, i]/t for k, p in enumerate(POL)}))
    return out

def run(name, seed):
    from exp_fresh_splits import split
    sc, yc, se, ye = split(name, seed); roc, thr, ix = calibrated_roc(sc[yc == 0], sc[yc == 1]); E0, E1 = (np.array([(s >= t).mean() for t in thr[ix]]) for s in (se[ye == 0], se[ye == 1]))
    (O/f'gap/gap_{name}_{seed}.json').write_text(json.dumps(dict(name=name, seed=seed, held_out=rows_for(roc, lambda q: (np.interp(q, roc[:, 0], E0), np.interp(q, roc[:, 0], E1))), calibration=rows_for(roc, lambda q: (q.copy(), f_of(roc, q))))))

LAB = dict(deepset_pooled='Injection', jailbreak_pooled='Jailbreak', neural_pooled='Injection, neural', llm_monitor='Code monitor', same='Agent, same', new_agent='Agent, new model', new_attack='Agent, new attack')

def summarize():
    out = {}; fm = lambda v: f'{v:.1f}' if v >= 10 else f'{v:.2f}'
    for tag, seeds in (('fresh', range(5, 25)), ('development', range(5))):
        R = {k: [json.loads((O/f'gap/gap_{k}_{s}.json').read_text()) for s in seeds] for k in LAB}; o = out[tag] = {}
        get = lambda k, p, T, src='held_out': np.array([[w[p] for w in r[src] if w['T'] == T] for r in R[k]])            # [split, cell]
        cat = lambda p, T, src='held_out': np.concatenate([get(k, p, T, src).ravel() for k in LAB])
        o['by_setting'] = {k: {T: {p: float(get(k, p, T).mean()) for p in (*POL, 'deplete')} for T in HOR} for k in LAB}
        o['mean_over_settings'] = {src: {T: {p: float(np.mean([get(k, p, T, src).mean() for k in LAB])) for p in (*POL, 'deplete', 'deplete_exact')} for T in HOR} for src in ('held_out', 'calibration')}
        E = {p: cat(p, 200) for p in (*POL, 'deplete', 'deplete_exact')}; w = lambda a, b: int((E[a] < E[b]-1e-9).sum())
        o['T200'] = dict(cells=len(E['Exact']), share_of_formula_loss_from_waiting=float(E['deplete'].sum()/E['Formula'].sum()), waiting_is_optimal_in=int((abs(E['Formula']-E['deplete']) < 1e-7).sum()), share_of_exact_loss_from_waiting=float(E['deplete_exact'].sum()/E['Exact'].sum()),
            wins={f'{a}<{b}': w(a, b) for a in POL for b in POL if a != b})
        o['settings_where_formula_beats_uniform'] = {T: [k for k in LAB if get(k, 'Formula', T).mean() < get(k, 'Uniform', T).mean()] for T in HOR}
        o['settings_where_lookahead_beats_uniform'] = {T: [k for k in LAB if get(k, 'Lookahead', T).mean() < get(k, 'Uniform', T).mean()] for T in HOR}
    o = out['fresh']; rows = list(LAB)+['mean']; g = lambda k, T, p: o['by_setting'][k][T][p] if k != 'mean' else o['mean_over_settings']['held_out'][T][p]
    tex = ''.join(('\\midrule\n' if k == 'mean' else '')+' & '.join([LAB.get(k, 'Mean')]+[fm(g(k, 200, p)) for p in ('Exact', 'Formula', 'deplete', 'Lookahead', 'Switch2', 'Uniform')]+[fm(g(k, 1600, p)) for p in ('Exact', 'Formula', 'Lookahead', 'Switch2', 'Uniform')])+' \\\\\n' for k in rows)
    P = O.parent.parent/'results'; (P/'table_gap.tex').write_text(tex+'\\bottomrule\\end{tabular}\n'); (O/'policy_gap.json').write_text(json.dumps(out, indent=1))
    import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
    plt.rcParams.update({'font.size': 7.5, 'axes.labelsize': 7.5, 'xtick.labelsize': 7, 'ytick.labelsize': 7, 'axes.spines.top': False, 'axes.spines.right': False, 'axes.edgecolor': '#bbbbbb', 'axes.labelcolor': '#191919', 'xtick.color': '#666666', 'ytick.color': '#666666', 'axes.grid': True, 'grid.color': '#ededed', 'grid.linewidth': .6, 'pdf.fonttype': 42})
    fig, ax = plt.subplots(figsize=(3.25, 2.1)); H = HOR[1:]
    for p, c, mk, l in (('Uniform', '#00b894', '^', 'uniform pace'), ('Formula', '#b5307a', 's', 'formula'), ('Lookahead', '#b5307a', 'D', 'formula, one-step look-ahead'), ('Exact', '#257de0', 'o', 'exact policy (ours)')):
        y = [g('mean', T, p) for T in H]; ax.plot(H, y, color=c, marker=mk, ms=4, lw=1.6, ls='--' if p == 'Lookahead' else '-', mfc='white' if p == 'Lookahead' else c, label=l)
    ax.set(xscale='log', xlabel='horizon $T$', ylabel='loss (% of $T$)', ylim=(0, None)); ax.set_xticks(H, [str(h) for h in H]); ax.minorticks_off(); ax.legend(fontsize=7, frameon=False, loc='lower center', bbox_to_anchor=(.46, 1), ncol=2, columnspacing=1.2, handlelength=2.2, borderaxespad=.2)
    ax.set_ylim(0, 1.08*max(g('mean', 200, p) for p in POL)); fig.tight_layout(pad=.3); fig.savefig(P/'figures/policy_gap.pdf', metadata={'CreationDate': None}); fig.savefig(P/'figures/policy_gap.png', dpi=200)
    print(json.dumps({t: {k: v for k, v in o.items() if k != 'by_setting'} for t, o in out.items()}, indent=1)); print(tex)

if __name__ == '__main__':
    warnings.filterwarnings('ignore'); (O/'gap').mkdir(exist_ok=True)
    summarize() if sys.argv[1] == 'summarize' else run(sys.argv[2], int(sys.argv[3]))
