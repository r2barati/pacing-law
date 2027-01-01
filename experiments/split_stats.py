"""Split-level uncertainty for the detector and agent tables and the headline
"% lower" figures of the paper.  numpy + stdlib only.

Reads   experiments/outputs/detector_audit_<name>_<seed>.json, agent_runs_<case>_<seed>.json
Writes  experiments/outputs/split_stats.json
        results/table_detector_sd.tex, results/table_neural_sd.tex, results/table_agent_sd.tex
        results/appendix_stats.tex

Definitions (identical to experiments/summarize_detector.py, summarize_agent.py and
make_pacing_law_assets.py, which use pandas):
  * a table cell is the mean over splits of the exact worst-case loss (x100, % of horizon);
  * a headline "lower by X%" is X = 100*(1 - mean(law)/mean(base)), both means taken over all
    (split, m, B) cells of the comparison (ratio of pooled means, "RoM");
  * "wins" counts cells with law < base - 1e-9.
Added here: per-split ratio, mean and range of per-split reductions, absolute gap in % of
horizon, per-budget ratio of means, and exact paired sign / sign-flip permutation tests over splits.
"""
import json, itertools, re, math, sys
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
O, P = ROOT/'experiments/outputs', ROOT/'results'
BS = (5, 10, 20, 40)

# ----------------------------------------------------------------------------- loading
def load_det(name):
    """{(hard, m, B, policy): np.array over seeds (sorted)}, plus seeds and AUCs."""
    files = sorted(O.glob(f'detector_audit_{name}_[0-9].json'))
    per = {}
    for f in files:
        for s, r in json.loads(f.read_text()).items():
            per[int(s)] = r
    seeds = sorted(per); D = {}
    for s in seeds:
        for row in per[s]['rows']:
            D.setdefault((row['hard'], row['m'], row['B'], row['policy']), {})[s] = row['adv']
    D = {k: np.array([v[s] for s in seeds]) for k, v in D.items() if len(v) == len(seeds)}
    return D, seeds, [per[s]['auc_test'] for s in seeds]

def load_agent(case):
    R = sorted((json.loads(p.read_text()) for p in O.glob(f'agent_runs_{case}_[0-9].json')), key=lambda r: r['seed'])
    seeds = [r['seed'] for r in R]; A = {}
    mets = [k for k in ('adaptive', 'stateless', 'recorded0.1', 'recorded0.3') if k in R[0]['rows'][0]]
    for met in mets:
        A[met] = {}
        for i, r in enumerate(R):
            for row in r['rows']:
                A[met].setdefault((row['m'], row['B'], row['policy']), [None]*len(R))[i] = row[met]
        A[met] = {k: np.array(v, float) for k, v in A[met].items()}
    return A, seeds, [r['auc_test'] for r in R]

DETN = ('deepset', 'deepset_pooled', 'jailbreak', 'jailbreak_pooled', 'neural', 'neural_pooled')
AGN = ('llm_monitor', 'same', 'new_agent', 'new_attack')
DET = {n: load_det(n) for n in DETN}
AG = {c: load_agent(c) for c in AGN}

# ----------------------------------------------------------------------------- tests
def sign_test(d):
    """Exact two-sided binomial sign test on the non-zero entries of d (ties dropped)."""
    d = np.asarray(d); d = d[np.abs(d) > 1e-12]; n = len(d); k = int((d > 0).sum())
    if n == 0: return dict(n=0, pos=0, p_two=1.0, p_one=1.0)
    pmf = [math.comb(n, i)/2**n for i in range(n+1)]
    p_hi = sum(pmf[k:]); p_lo = sum(pmf[:k+1])
    return dict(n=n, pos=k, p_two=min(1.0, 2*min(p_hi, p_lo)), p_one=p_hi, p_min_two=min(1.0, 2/2**n))

def perm_test(d):
    """Exact paired sign-flip permutation test of mean(d)=0 over all 2^n flips."""
    d = np.asarray(d, float); n = len(d); obs = d.mean()
    flips = np.array(list(itertools.product((1, -1), repeat=n)))
    m = (flips*d).mean(1); tol = 1e-12*max(1, abs(obs))
    return dict(n=n, p_two=float((np.abs(m) >= abs(obs)-tol).mean()), p_one=float((m >= obs-tol).mean()), p_min_two=2/2**n)

def compare(a, b, Bvec):
    """a, b: (splits, cells) losses (fractions of horizon) of 'ours' and the baseline; Bvec: budget per cell."""
    S = a.shape[0]
    rom = a.mean()/b.mean()
    ps = a.mean(1)/b.mean(1)                       # per-split ratio of means
    gap = 100*(b - a)                              # positive = ours lower, in % of horizon
    per_B = {int(B): float(1 - a[:, Bvec == B].mean()/b[:, Bvec == B].mean()) for B in np.unique(Bvec)}
    loo = [float(1 - np.delete(a, s, 0).mean()/np.delete(b, s, 0).mean()) for s in range(S)] if S > 1 else None
    return dict(
        cells=int(a.size), wins=int((a < b-1e-9).sum()), losses=int((a > b+1e-9).sum()),
        wins_per_split=[int((a[s] < b[s]-1e-9).sum()) for s in range(S)],
        mean_ours_pct=100*float(a.mean()), mean_base_pct=100*float(b.mean()),
        ratio_of_means=float(rom), reduction_pooled=float(1-rom), increase_pooled=float(rom-1),
        reduction_per_split=[float(1-x) for x in ps],
        reduction_mean_of_splits=float(np.mean(1-ps)), reduction_sd_splits=float(np.std(1-ps, ddof=1)) if S > 1 else None,
        reduction_range=[float((1-ps).min()), float((1-ps).max())],
        abs_gap_pct=float(gap.mean()), abs_gap_per_split=[float(x) for x in gap.mean(1)],
        abs_gap_sd_splits=float(np.std(gap.mean(1), ddof=1)) if S > 1 else None,
        reduction_per_budget=per_B, reduction_leave_one_split_out=loo,
        base_mean_pct_per_budget={int(B): 100*float(b[:, Bvec == B].mean()) for B in np.unique(Bvec)},
        share_of_gap_from_B5=float((b-a)[:, Bvec == 5].sum()/(b-a).sum()) if abs((b-a).sum()) > 1e-12 else None,
        sign_test=sign_test(gap.mean(1)) if S > 1 else None,
        perm_test=perm_test(gap.mean(1)) if S > 1 else None,
        n_splits=S)

def det_arr(name, h, ms, p):
    D = DET[name][0]
    keys = [(h, m, B) for m in ms for B in BS]
    return np.stack([D[(h, m, B, p)] for h, m, B in keys], 1), np.array([B for _, _, B in keys])

def ag_arr(case, met, p, ms=(1, 2)):
    A = AG[case][0][met]; keys = [(m, B) for m in ms for B in BS]
    return np.stack([A[(m, B, p)] for m, B in keys], 1), np.array([B for _, B in keys])

def det_cmp(name, h, ms, ours, base):
    a, Bv = det_arr(name, h, ms, ours); b, _ = det_arr(name, h, ms, base); return compare(a, b, Bv)

def ag_cmp(case, met, ours, base):
    a, Bv = ag_arr(case, met, ours); b, _ = ag_arr(case, met, base); return compare(a, b, Bv)

# ----------------------------------------------------------------------------- tables
N = [('MasterLaw', r'\textbf{Pacing policy (ours)}$^\dagger$'), ('SilentLaw', r'\textbf{Silent policy (ours)}'), ('MasterLaw-Certified', r'Pacing policy, certified ROC$^\dagger$'), ('MasterLaw-Robust', r'Pacing policy, tail ROC$^\dagger$'), ('BufferBlind', 'Buffer-blind policy'), ('UniformPace+Det', 'Uniform pace + detector'), ('FixedThreshold', 'Fixed threshold'), ('AlertGreedy', 'Alert-greedy (10\\% FPR)'), ('DetectorBlind', r'Minimax, no detector$^\dagger$'), ('UniformRandom', 'Uniform random')]
fm = lambda v: f'{v:.1f}' if v >= 10 else f'{v:.2f}'
SD = lambda s, dec: r'{\tiny$\pm$%.*f}' % (dec, s)

def orig_rows(fn):
    """Numbers per row of an existing generated table, for the reproduction check."""
    txt = (P/f'{fn}.tex').read_text().split('\n')
    return [re.findall(r'(?<![\w$=])(\d+\.\d+)(?![\w$])', ' & '.join(l.split(' & ')[1:])) for l in txt if ' & ' in l]

out = dict(tables={}, headlines={}, mismatches=[])
for fn, names in (('table_detector', ('deepset', 'deepset_pooled', 'jailbreak', 'jailbreak_pooled')), ('table_neural', ('neural', 'neural_pooled'))):
    cols = [(n, h, m) for n in names for h, m in ((1.0, 1), (1.0, 2), (.25, 1))]
    cell = {(p, c): 100*DET[c[0]][0][(c[1], c[2], 20, p)] for p, _ in N for c in cols}
    best = {c: min(cell[(p, c)].mean() for p, _ in N) for c in cols}
    L, T = [], {}
    for p, l in N:
        parts = [l]
        for c in cols:
            x = cell[(p, c)]; mu = x.mean(); sd = x.std(ddof=1) if len(x) > 1 else None
            s = fm(mu); dec = 1 if mu >= 10 else 2
            if sd is not None: s += SD(sd, dec)
            parts.append((r'\textbf{%s}' % s) if fm(mu) == fm(best[c]) else s)
            T[f'{c[0]}|hard{c[1]}|m{c[2]}|B20|{p}'] = dict(mean=float(mu), sd=None if sd is None else float(sd), se=None if sd is None else float(sd/np.sqrt(len(x))), n=len(x), per_split=[float(v) for v in x], min=float(x.min()), max=float(x.max()))
        L.append(' & '.join(parts) + r' \\')
    (P/f'{fn}_sd.tex').write_text('\n'.join(L) + '\n\\bottomrule\\end{tabular}\n')
    out['tables'][fn] = T
    # reproduction check against the printed table
    for (p, _), ref in zip(N, orig_rows(fn)):
        mine = [fm(cell[(p, c)].mean()) for c in cols]
        if mine != ref: out['mismatches'].append(dict(table=fn, policy=p, paper=ref, recomputed=mine))

A_N = N[:1] + [(f'SafeAdvice{e}', r'\quad + safe advice, $\epsilon=%s$$^\dagger$' % e) for e in (.1, .5)] + N[1:]
A_N = [(p, l) for p, l in A_N if (1, 5, p) in AG['same'][0]['adaptive']]
acols = [('llm_monitor', 'adaptive'), ('llm_monitor', 'stateless')] + [(c, k) for c in ('same', 'new_agent', 'new_attack') for k in ('adaptive', 'stateless', 'recorded0.1')]
acell = {(p, c): 100*ag_arr(c[0], c[1], p)[0].mean(1) for p, _ in A_N for c in acols}   # per-split mean over (m, B)
abest = {c: min(acell[(p, c)].mean() for p, _ in A_N) for c in acols}
L, T = [], {}
for p, l in A_N:
    parts = [l]
    for c in acols:
        x = acell[(p, c)]; mu, sd = x.mean(), x.std(ddof=1); s = f'{mu:.1f}' + SD(sd, 1)
        parts.append((r'\textbf{%s}' % s) if f'{mu:.1f}' == f'{abest[c]:.1f}' else s)
        T[f'{c[0]}|{c[1]}|{p}'] = dict(mean=float(mu), sd=float(sd), se=float(sd/np.sqrt(len(x))), n=len(x), per_split=[float(v) for v in x], min=float(x.min()), max=float(x.max()))
    L.append(' & '.join(parts) + r' \\')
(P/'table_agent_sd.tex').write_text('\n'.join(L) + '\n\\bottomrule\\end{tabular}\n')
out['tables']['table_agent'] = T
for (p, _), ref in zip(A_N, orig_rows('table_agent')):
    mine = [f'{acell[(p, c)].mean():.1f}' for c in acols]
    if mine != ref: out['mismatches'].append(dict(table='table_agent', policy=p, paper=ref, recomputed=mine))

# ----------------------------------------------------------------------------- headlines
# (key, where, paper text, computation, which pooled quantity the paper prints, expected printed value(s))
H = out['headlines']
def add(key, where, text, res, quantity, expect_pct=None, expect_wins=None, expect_losses=None):
    v = {'reduction': res['reduction_pooled'], 'increase': res['increase_pooled'],
         'base_lower': 1 - 1/res['ratio_of_means'], 'base_higher': 1/res['ratio_of_means'] - 1}[quantity]
    res = dict(res, where=where, paper=text, quantity=quantity, printed_value=round(100*v),
               value=float(v), expect_pct=expect_pct, expect_wins=expect_wins, expect_losses=expect_losses)
    ok = (expect_pct is None or round(100*v) == expect_pct) and (expect_wins is None or res['wins'] == expect_wins) and (expect_losses is None or res['losses'] == expect_losses)
    res['matches_paper'] = ok; H[key] = res
    if not ok: out['mismatches'].append(dict(headline=key, paper=text, recomputed_pct=100*v, wins=res['wins'], losses=res['losses']))

M1 = (1, 2)
add('det_inj_law_vs_unif', 'abstract, Sec. 5.2', '40/40, 47% lower (injection, random)', det_cmp('deepset_pooled', 1., M1, 'MasterLaw', 'UniformPace+Det'), 'reduction', 47, 40)
add('det_jb_law_vs_unif', 'abstract, Sec. 5.2', '40/40, 99% lower (jailbreak, random)', det_cmp('jailbreak_pooled', 1., M1, 'MasterLaw', 'UniformPace+Det'), 'reduction', 99, 40)
add('det_inj_law_vs_bb', 'Sec. 5.2', '33/40 vs buffer-blind (injection, random)', det_cmp('deepset_pooled', 1., M1, 'MasterLaw', 'BufferBlind'), 'reduction', None, 33)
add('det_jb_law_vs_bb', 'Sec. 5.2', '37/40 vs buffer-blind (jailbreak, random)', det_cmp('jailbreak_pooled', 1., M1, 'MasterLaw', 'BufferBlind'), 'reduction', None, 37)
add('neu_law_vs_unif', 'abstract, Sec. 5.2', '38/40, 34% lower (neural, random)', det_cmp('neural_pooled', 1., M1, 'MasterLaw', 'UniformPace+Det'), 'reduction', 34, 38)
add('neu_law_vs_bb', 'Sec. 5.2', '40/40, 58% lower vs buffer-blind (neural, random)', det_cmp('neural_pooled', 1., M1, 'MasterLaw', 'BufferBlind'), 'reduction', 58, 40)
add('neuoff_law_vs_unif', 'Sec. 5.2', '8/8, 42% lower (neural, official, 1 split)', det_cmp('neural', 1., M1, 'MasterLaw', 'UniformPace+Det'), 'reduction', 42, 8)
add('neuoff_bb_vs_law', 'Sec. 5.2', 'buffer-blind better in 7/8, 14% lower mean (neural, official)', det_cmp('neural', 1., M1, 'MasterLaw', 'BufferBlind'), 'base_lower', 14, None, 7)
add('det_inj_silent_vs_unif', 'abstract, Sec. 5.2', '38/40, 32% lower (silent, injection, random)', det_cmp('deepset_pooled', 1., M1, 'SilentLaw', 'UniformPace+Det'), 'reduction', 32, 38)
add('det_jb_silent_vs_unif', 'abstract, Sec. 5.2', '40/40, 99% lower (silent, jailbreak, random)', det_cmp('jailbreak_pooled', 1., M1, 'SilentLaw', 'UniformPace+Det'), 'reduction', 99, 40)
add('det_inj_silent_vs_bb', 'Sec. 5.2', '29/40 vs buffer-blind (silent, injection, random)', det_cmp('deepset_pooled', 1., M1, 'SilentLaw', 'BufferBlind'), 'reduction', None, 29)
add('det_jb_silent_vs_bb', 'Sec. 5.2', '32/40 vs buffer-blind (silent, jailbreak, random)', det_cmp('jailbreak_pooled', 1., M1, 'SilentLaw', 'BufferBlind'), 'reduction', None, 32)
add('neu_silent_vs_unif', 'abstract, Sec. 5.2', '37/40, 24% lower (silent, neural, random)', det_cmp('neural_pooled', 1., M1, 'SilentLaw', 'UniformPace+Det'), 'reduction', 24, 37)
add('neu_silent_vs_bb', 'Sec. 5.2', '40/40 vs buffer-blind (silent, neural, random)', det_cmp('neural_pooled', 1., M1, 'SilentLaw', 'BufferBlind'), 'reduction', None, 40)
add('detoff_inj_silent_vs_bb', 'Sec. 5.2', '9/40 vs buffer-blind (silent, injection, official)', det_cmp('deepset', 1., M1, 'SilentLaw', 'BufferBlind'), 'reduction', None, 9)
add('neuoff_silent_vs_bb', 'Sec. 5.2', '0/8 vs buffer-blind (silent, neural, official)', det_cmp('neural', 1., M1, 'SilentLaw', 'BufferBlind'), 'reduction', None, 0)
for n, e in (('deepset_pooled', None), ('jailbreak_pooled', None), ('neural_pooled', None)):
    add(f'silent_cost_{n}', 'Sec. 5.2', 'not noticing raises our loss by 15-65% (random)', det_cmp(n, 1., M1, 'MasterLaw', 'SilentLaw'), 'base_higher')
    H[f'silent_cost_{n}']['increase_silent_over_law'] = H[f'silent_cost_{n}']['value']
add('detoff_inj_law_vs_bb', 'Sec. 5.2', '11 wins, 29 losses vs buffer-blind (injection, official)', det_cmp('deepset', 1., M1, 'MasterLaw', 'BufferBlind'), 'reduction', None, 11, 29)
for n, e in (('deepset_pooled', 9), ('deepset', 18), ('neural_pooled', 26), ('neural', 37)):
    add(f'evasion_{n}', 'Sec. 5.2', f'hard quarter: detector-free better by {e}% (all m, all B)', det_cmp(n, .25, (0, 1, 2), 'MasterLaw', 'DetectorBlind'), 'base_lower', e)
add('cert_inj_vs_plugin', 'Sec. 5.2', 'certified loses to plug-in in 50/60 random injection cells', det_cmp('deepset_pooled', 1., (0, 1, 2), 'MasterLaw-Certified', 'MasterLaw'), 'reduction', None, None, 50)
add('cert_jb_vs_plugin', 'Sec. 5.2', 'certified wins in 1/60 random jailbreak cells', det_cmp('jailbreak_pooled', 1., (0, 1, 2), 'MasterLaw-Certified', 'MasterLaw'), 'reduction', None, 1)
for n in DETN:
    add(f'tail_vs_law_hard_{n}', 'Sec. 5.2', 'tail ROC lowers hard-quarter loss in all six settings', det_cmp(n, .25, (0, 1, 2), 'MasterLaw-Robust', 'MasterLaw'), 'reduction')
for n in ('deepset', 'deepset_pooled', 'neural', 'neural_pooled'):
    add(f'tail_vs_db_hard_{n}', 'Sec. 5.2', 'tail ROC still loses to detector-free in 3 of 4 injection settings', det_cmp(n, .25, (0, 1, 2), 'MasterLaw-Robust', 'DetectorBlind'), 'increase')
for n in ('deepset_pooled', 'neural_pooled'):
    add(f'tail_cost_ordinary_{n}', 'Sec. 5.2', 'tail ROC raises ordinary injection loss by up to 3x (random)', det_cmp(n, 1., (0, 1, 2), 'MasterLaw-Robust', 'MasterLaw'), 'increase')
add('agent_code_law_vs_unif', 'abstract, Sec. 5.3', '45% lower, 38-40/40 (code monitor, adaptive)', ag_cmp('llm_monitor', 'adaptive', 'MasterLaw', 'UniformPace+Det'), 'reduction', 45)
add('agent_same_law_vs_unif', 'abstract, Sec. 5.3', '41% lower, 38-40/40 (same agent, adaptive)', ag_cmp('same', 'adaptive', 'MasterLaw', 'UniformPace+Det'), 'reduction', 41)
add('agent_new_law_vs_unif', 'abstract, Sec. 5.3', '47% lower, 38-40/40 (new agent, adaptive)', ag_cmp('new_agent', 'adaptive', 'MasterLaw', 'UniformPace+Det'), 'reduction', 47)
add('agent_attack_law_vs_unif', 'abstract, Sec. 5.3', '10% lower, 27/40 (new attack, adaptive)', ag_cmp('new_attack', 'adaptive', 'MasterLaw', 'UniformPace+Det'), 'reduction', 10, 27)
for c, e in (('llm_monitor', 35), ('same', 29), ('new_agent', 33)):
    add(f'agent_{c}_silent_vs_unif', 'Sec. 5.3', f'silent law keeps {e}% (adaptive)', ag_cmp(c, 'adaptive', 'SilentLaw', 'UniformPace+Det'), 'reduction', e)
add('agent_attack_silent_vs_unif', 'Sec. 5.3', 'silent law 2% worse than uniform (new attack, adaptive)', ag_cmp('new_attack', 'adaptive', 'SilentLaw', 'UniformPace+Det'), 'increase', 2)
for c, e in (('same', 21), ('new_agent', 31), ('new_attack', 10)):
    add(f'agent_{c}_rec_law_vs_unif', 'Sec. 5.3', f'recorded timing (10%): {e}% lower', ag_cmp(c, 'recorded0.1', 'MasterLaw', 'UniformPace+Det'), 'reduction', e)
for c in AGN:
    add(f'agent_{c}_stat_bb_vs_law', 'Sec. 5.3', 'stateless: buffer-blind 6-23% lower than ours', ag_cmp(c, 'stateless', 'MasterLaw', 'BufferBlind'), 'base_lower')
add('agent_new_agent_rec1_bb_vs_law', 'Sec. 5.3', 'recorded 10%: buffer-blind 4% better (new agent)', ag_cmp('new_agent', 'recorded0.1', 'MasterLaw', 'BufferBlind'), 'base_lower', 4)
add('agent_same_rec3_bb_vs_law', 'Sec. 5.3', 'recorded 30%: buffer-blind 5% better (same agent)', ag_cmp('same', 'recorded0.3', 'MasterLaw', 'BufferBlind'), 'base_lower', 5)
add('agent_new_agent_rec3_bb_vs_law', 'Sec. 5.3', 'recorded 30%: buffer-blind 17% better (new agent)', ag_cmp('new_agent', 'recorded0.3', 'MasterLaw', 'BufferBlind'), 'base_lower', 17)
for c, e in zip(AGN, (44, 40, 46, 8)):
    add(f'safe_{c}_adapt_cost', 'abstract, Sec. 5.3', 'safe advice (eps=0.1) raises adaptive loss by 1-2% over the law', ag_cmp(c, 'adaptive', 'MasterLaw', 'SafeAdvice0.1'), 'base_higher')
    H[f'safe_{c}_adapt_cost']['increase_safe_over_law'] = H[f'safe_{c}_adapt_cost']['value']
    add(f'safe_{c}_adapt_vs_law', 'abstract, Sec. 5.3', 'same as safe_*_adapt_cost, with safe advice as the policy (negative reduction = cost)', ag_cmp(c, 'adaptive', 'SafeAdvice0.1', 'MasterLaw'), 'increase')
    add(f'safe_{c}_vs_unif', 'Sec. 5.3', f'safe advice still {e}% below uniform (adaptive)', ag_cmp(c, 'adaptive', 'SafeAdvice0.1', 'UniformPace+Det'), 'reduction', e)
    add(f'safe_{c}_stat_gain', 'Sec. 5.3', 'safe advice lowers stateless loss by 4-13%', ag_cmp(c, 'stateless', 'SafeAdvice0.1', 'MasterLaw'), 'reduction')
    # fraction of our policy's stateless deficit to buffer-blind recovered by safe advice
    law, _ = ag_arr(c, 'stateless', 'MasterLaw'); sa, _ = ag_arr(c, 'stateless', 'SafeAdvice0.1'); bb, _ = ag_arr(c, 'stateless', 'BufferBlind')
    pooled = (law.mean()-sa.mean())/(law.mean()-bb.mean()); ps = (law.mean(1)-sa.mean(1))/(law.mean(1)-bb.mean(1))
    H[f'safe_{c}_recovered'] = dict(where='abstract, Sec. 5.3', paper='recovers 53-68% of the difference (stateless)', quantity='(law-safe)/(law-BB), pooled means',
        value=float(pooled), printed_value=round(100*pooled), per_split=[float(x) for x in ps], mean_of_splits=float(ps.mean()), range=[float(ps.min()), float(ps.max())],
        deficit_per_split_pct=[float(x) for x in 100*(law.mean(1)-bb.mean(1))], recovered_per_split_pct=[float(x) for x in 100*(law.mean(1)-sa.mean(1))], n_splits=len(ps))

# range claims made in the text (checked on printed integers)
def rng(keys, field='printed_value'): v = [H[k][field] for k in keys]; return [min(v), max(v)]
out['range_claims'] = {
    'law_vs_unif_adaptive_41_47': rng(['agent_code_law_vs_unif', 'agent_same_law_vs_unif', 'agent_new_law_vs_unif']),
    'law_vs_unif_adaptive_wins_38_40': [H[k]['wins'] for k in ('agent_code_law_vs_unif', 'agent_same_law_vs_unif', 'agent_new_law_vs_unif')],
    'silent_cost_15_65': [round(100*H[f'silent_cost_{n}']['increase_silent_over_law']) for n in ('deepset_pooled', 'jailbreak_pooled', 'neural_pooled')],
    'stat_bb_vs_law_6_23': rng([f'agent_{c}_stat_bb_vs_law' for c in AGN]),
    'safe_adapt_cost_1_2': [round(100*H[f'safe_{c}_adapt_cost']['increase_safe_over_law']) for c in AGN],
    'safe_adapt_cost_1_2_unrounded': [100*H[f'safe_{c}_adapt_cost']['increase_safe_over_law'] for c in AGN],
    'safe_stat_gain_4_13': rng([f'safe_{c}_stat_gain' for c in AGN]),
    'safe_recovered_53_68': rng([f'safe_{c}_recovered' for c in AGN]),
}
exp_rng = {'law_vs_unif_adaptive_41_47': [41, 47], 'stat_bb_vs_law_6_23': [6, 23], 'safe_stat_gain_4_13': [4, 13], 'safe_recovered_53_68': [53, 68]}
for k, e in exp_rng.items():
    if out['range_claims'][k] != e: out['mismatches'].append(dict(range_claim=k, paper=e, recomputed=out['range_claims'][k]))
w = out['range_claims']['law_vs_unif_adaptive_wins_38_40']
if not all(38 <= x <= 40 for x in w): out['mismatches'].append(dict(range_claim='38 to 40 of 40', recomputed=w))
tl = [H[f'tail_vs_law_hard_{n}']['reduction_pooled'] > 0 for n in DETN]; out['range_claims']['tail_lowers_hard_loss_6_of_6'] = sum(tl)
if sum(tl) != 6: out['mismatches'].append(dict(range_claim='tail ROC lowers hard loss in all six', recomputed=sum(tl)))
td = sum(H[f'tail_vs_db_hard_{n}']['increase_pooled'] > 0 for n in ('deepset', 'deepset_pooled', 'neural', 'neural_pooled')); out['range_claims']['tail_loses_to_db_3_of_4'] = int(td)
if td != 3: out['mismatches'].append(dict(range_claim='tail ROC loses to detector-free in 3/4', recomputed=int(td)))
out['range_claims']['tail_cost_ordinary_ratio'] = [H[f'tail_cost_ordinary_{n}']['ratio_of_means'] for n in ('deepset_pooled', 'neural_pooled')]
out['range_claims']['monitor_auc_new_attack'] = [min(AG['new_attack'][2]), max(AG['new_attack'][2])]
v = out['range_claims']['silent_cost_15_65']
if min(v) != 15 or max(v) != 65: out['mismatches'].append(dict(range_claim='silent cost 15-65%', recomputed=v))
v = out['range_claims']['safe_adapt_cost_1_2']
if min(v) < 1 or max(v) > 2: out['mismatches'].append(dict(range_claim='safe advice adaptive cost 1-2%', recomputed=out['range_claims']['safe_adapt_cost_1_2_unrounded']))
out['aucs'] = {n: DET[n][2] for n in DETN} | {c: AG[c][2] for c in AGN}
(O/'split_stats.json').write_text(json.dumps(out, indent=1, default=float))

# ----------------------------------------------------------------------------- appendix
def neg(t): return t.replace('-', '$-$', 1) if t.startswith('-') else t
def pct(x): return neg(f'{100*x:.0f}') if round(100*x) != 0 else '0'
def pp(x): return neg(f'{x:.2f}')
def prow(lab, k, show_q=True):
    h = H[k]; lo, hi = h['reduction_range']; g = h['abs_gap_per_split']
    pb = [h['reduction_per_budget'][B] for B in BS]
    st, pt = h['sign_test'], h['perm_test']
    return (f"{lab} & {h['wins']}/{h['cells']} & {pct(h['reduction_pooled'])} & {pct(h['reduction_mean_of_splits'])} & "
            f"{pct(lo)} to {pct(hi)} & {pp(h['abs_gap_pct'])} & {pp(min(g))} to {pp(max(g))} & "
            f"{'/'.join(pct(x) for x in pb)} & {st['pos']}/{st['n']} & {st['p_two']:.3g} & {pt['p_two']:.3g} \\\\")
ROWS = [('\\multicolumn{11}{l}{\\emph{Detectors, random splits, $m\\in\\{1,2\\}$ (Table~\\ref{tab:det}, \\ref{tab:neural-sd})}}', None),
        ('Injection: ours vs uniform', 'det_inj_law_vs_unif'), ('Jailbreak: ours vs uniform', 'det_jb_law_vs_unif'),
        ('Neural: ours vs uniform', 'neu_law_vs_unif'), ('Injection: ours vs buffer-blind', 'det_inj_law_vs_bb'),
        ('Jailbreak: ours vs buffer-blind', 'det_jb_law_vs_bb'), ('Neural: ours vs buffer-blind', 'neu_law_vs_bb'),
        ('Injection: silent policy vs uniform', 'det_inj_silent_vs_unif'), ('Jailbreak: silent policy vs uniform', 'det_jb_silent_vs_unif'),
        ('Neural: silent policy vs uniform', 'neu_silent_vs_unif'),
        ('\\multicolumn{11}{l}{\\emph{Agents, adaptive adversary, $m\\in\\{1,2\\}$ (Figure~\\ref{fig:agents})}}', None),
        ('Code monitor: ours vs uniform', 'agent_code_law_vs_unif'), ('Same agent: ours vs uniform', 'agent_same_law_vs_unif'),
        ('New agent: ours vs uniform', 'agent_new_law_vs_unif'), ('New attack: ours vs uniform', 'agent_attack_law_vs_unif'),
        ('Code monitor: silent policy vs uniform', 'agent_llm_monitor_silent_vs_unif'), ('Same agent: silent policy vs uniform', 'agent_same_silent_vs_unif'),
        ('New agent: silent policy vs uniform', 'agent_new_agent_silent_vs_unif'), ('New attack: silent policy vs uniform', 'agent_attack_silent_vs_unif'),
        ('Code monitor: safe advice vs uniform', 'safe_llm_monitor_vs_unif'), ('Same agent: safe advice vs uniform', 'safe_same_vs_unif'),
        ('New agent: safe advice vs uniform', 'safe_new_agent_vs_unif'), ('New attack: safe advice vs uniform', 'safe_new_attack_vs_unif'),
        ('\\multicolumn{11}{l}{\\emph{Agents, adaptive adversary: safe advice ($\\epsilon=0.1$) vs the pacing policy}}', None),
        ('Code monitor ', 'safe_llm_monitor_adapt_vs_law'), ('Same agent ', 'safe_same_adapt_vs_law'), ('New agent ', 'safe_new_agent_adapt_vs_law'), ('New attack ', 'safe_new_attack_adapt_vs_law'),
        ('\\multicolumn{11}{l}{\\emph{Agents, stateless attacker: safe advice ($\\epsilon=0.1$) vs the pacing policy}}', None),
        ('Code monitor', 'safe_llm_monitor_stat_gain'), ('Same agent', 'safe_same_stat_gain'), ('New agent', 'safe_new_agent_stat_gain'), ('New attack', 'safe_new_attack_stat_gain')]
body = '\n'.join(l + ' \\\\' if k is None else prow(l, k) for l, k in ROWS)
LABC = dict(llm_monitor='code monitor', same='same agent', new_agent='new agent', new_attack='new attack')
rec = ' '.join(f"For the {LABC[c]} it is {H[f'safe_{c}_recovered']['printed_value']}\\% ({pct(min(H[f'safe_{c}_recovered']['range']))} to {pct(max(H[f'safe_{c}_recovered']['range']))})." for c in AGN)   # one sentence per setting
neuoff = H['neuoff_law_vs_unif']
app = rf"""% Generated by scripts/split_stats.py from experiments/outputs/*.json; do not edit by hand.
\subsection{{Variation across splits, with full tables}}\label{{app:splits}}
Every policy is evaluated on five splits (seeds $0$--$4$). For the \emph{{random}} columns the data are pooled, de-duplicated and re-split. For the \emph{{official}} TF--IDF columns the test split is fixed and only the detector fit and its calibration ROC change. The neural detector on the official split is a single split. A loss is the exact worst-case loss in \% of the horizon. A cell is one combination of a split, $m$ and $B$. Let a policy $\pi$ and a baseline $\beta$ be evaluated on the same cells $\mathcal C$. A figure ``lower by $X\%$'' in the text means
\[X=100\Big(1-\textstyle\sum_{{c\in\mathcal C}}L_\pi(c)\big/\sum_{{c\in\mathcal C}}L_\beta(c)\Big).\]
This is a ratio of means pooled over splits, $m\in\{{1,2\}}$ and $B\in\{{5,10,20,40\}}$. Cells with small $B$ have the largest losses and so carry the most weight. ``Higher by $X\%$'' is the same ratio minus one. A count such as $38/40$ counts cells in which $\pi$ has strictly lower loss. Its $40$ cells are $8$ per split and are not independent.

Table~\ref{{tab:splitstats}} gives the pooled figure for each comparison. It adds the mean and range of the same ratio within each split. It also gives the mean gap $L_\beta-L_\pi$ in percentage points of the horizon and the pooled ratio within each budget. Two exact paired tests use the five per-split mean gaps. One is a two-sided sign test and the other a two-sided sign-flip permutation test. With five splits the smallest attainable two-sided $p$ is $2/2^5=0.0625$ for both tests. The one-sided minimum is $0.03125$. The neural detector has one official split only, so no split-level test is possible there. In its $8$ cells the pacing policy is {pct(neuoff['reduction_pooled'])}\% lower than uniform pacing and wins {neuoff['wins']}/{neuoff['cells']}.
\begin{{table}}[h]\centering\scriptsize\setlength{{\tabcolsep}}{{3pt}}
\caption{{Split-level variation of the headline comparisons. \emph{{Pooled}}: the figure in the text. \emph{{Split mean}} and \emph{{range}}: the same ratio within each of the five splits. \emph{{Gap}}: mean of $L_\beta-L_\pi$ in percentage points of the horizon and its range over splits. \emph{{By $B$}}: pooled reduction within $B=5/10/20/40$. \emph{{Splits}}: splits in which $\pi$ has the lower mean loss. $p$: exact two-sided sign test and sign-flip permutation test over the five splits (minimum $0.0625$). Negative entries: $\pi$ has the higher loss.}}\label{{tab:splitstats}}
\begin{{tabular}}{{lcccccccccc}}\toprule
& & \multicolumn{{3}}{{c}}{{Lower by (\%)}} & \multicolumn{{2}}{{c}}{{Gap (pp)}} & By $B$ (\%) & & \multicolumn{{2}}{{c}}{{$p$}}\\\cmidrule(lr){{3-5}}\cmidrule(lr){{6-7}}\cmidrule(lr){{10-11}}
Comparison & Wins & Pooled & Split mean & Range & Mean & Range & $5/10/20/40$ & Splits & Sign & Perm.\\\midrule
{body}
\bottomrule\end{{tabular}}\end{{table}}

Against the stateless attacker our policy has a deficit to the buffer-blind rule. Safe advice recovers the fraction $(L_{{\rm ours}}-L_{{\rm safe}})/(L_{{\rm ours}}-L_{{\rm BB}})$ of it on pooled means. The range within splits is in parentheses. {rec}

Tables~\ref{{tab:det-sd}}--\ref{{tab:agent-sd}} cover all policies. They extend Table~\ref{{tab:det}} and Figure~\ref{{fig:agents}}. Small type gives the standard deviation over the five splits. The standard error is this number divided by $\sqrt5$. In Tables~\ref{{tab:det-sd}} and~\ref{{tab:neural-sd}} each entry is one cell with $B=20$ per split. In Table~\ref{{tab:agent-sd}} each split contributes its mean over $m\in\{{1,2\}}$ and $B\in\{{5,10,20,40\}}$. Bold marks the lowest mean.
\begin{{table}}[h]\centering\footnotesize\setlength{{\tabcolsep}}{{2.4pt}}
\caption{{Table~\ref{{tab:det}} with $\pm$ one standard deviation over the five splits. The official columns use five detector fits on the fixed test split.}}\label{{tab:det-sd}}
\resizebox{{\textwidth}}{{!}}{{\begin{{tabular}}{{lcccccccccccc}}\toprule
& \multicolumn{{3}}{{c}}{{Injection, official}} & \multicolumn{{3}}{{c}}{{Injection, random}} & \multicolumn{{3}}{{c}}{{Jailbreak, official}} & \multicolumn{{3}}{{c}}{{Jailbreak, random}}\\\cmidrule(lr){{2-4}}\cmidrule(lr){{5-7}}\cmidrule(lr){{8-10}}\cmidrule(lr){{11-13}}
Policy & $m{{=}}1$ & $m{{=}}2$ & Hard & $m{{=}}1$ & $m{{=}}2$ & Hard & $m{{=}}1$ & $m{{=}}2$ & Hard & $m{{=}}1$ & $m{{=}}2$ & Hard\\\midrule
\input{{table_detector_sd.tex}}}}\end{{table}}
\begin{{table}}[h]\centering\footnotesize\setlength{{\tabcolsep}}{{3pt}}
\caption{{The same as Table~\ref{{tab:det-sd}} for the pretrained neural detector on prompt injection. \emph{{Official}} is one fixed split and has no standard deviation.}}\label{{tab:neural-sd}}
\begin{{tabular}}{{lcccccc}}\toprule
& \multicolumn{{3}}{{c}}{{Official}} & \multicolumn{{3}}{{c}}{{Random}}\\\cmidrule(lr){{2-4}}\cmidrule(lr){{5-7}}
Policy & $m{{=}}1$ & $m{{=}}2$ & Hard & $m{{=}}1$ & $m{{=}}2$ & Hard\\\midrule
\input{{table_neural_sd.tex}}\end{{table}}
\begin{{table}}[h]\centering\footnotesize\setlength{{\tabcolsep}}{{2.4pt}}
\caption{{Real agents. Loss in \% of the horizon at $T=200$ with $\pm$ one standard deviation over the five per-split means. \emph{{Adapt.}}: adaptive attacker. \emph{{Stat.}}: stateless attacker. \emph{{Rec.}}: recorded timing with $10\%$ of runs exposed. $^\dagger$Needs tolerated failures to be noticed.}}\label{{tab:agent-sd}}
\resizebox{{\textwidth}}{{!}}{{\begin{{tabular}}{{lccccccccccc}}\toprule
& \multicolumn{{2}}{{c}}{{LLM code monitor}} & \multicolumn{{3}}{{c}}{{Tool agent, same}} & \multicolumn{{3}}{{c}}{{Tool agent, new model}} & \multicolumn{{3}}{{c}}{{Tool agent, new attack}}\\\cmidrule(lr){{2-3}}\cmidrule(lr){{4-6}}\cmidrule(lr){{7-9}}\cmidrule(lr){{10-12}}
Policy & Adapt. & Stat. & Adapt. & Stat. & Rec. & Adapt. & Stat. & Rec. & Adapt. & Stat. & Rec.\\\midrule
\input{{table_agent_sd.tex}}}}\end{{table}}
"""
(P/'appendix_stats.tex').write_text(app)

BODY = ('Pacing policy (ours)', 'safe advice', 'Silent policy (ours)', 'Buffer-blind policy', 'Uniform pace + detector', 'Minimax, no detector')     # rows shown in the main text
for n in ('detector',):
    L = (P/f'table_{n}_sd.tex').read_text().split('\n')
    (P/f'table_{n}_body.tex').write_text('% Rows of the corresponding _sd table; the full table, with every policy and the standard deviations, is in the appendix. Written by split_stats.py.\n' + '\n'.join(re.sub(r'\{\\tiny\$\\pm\$[\d.]+\}', '', l) for l in L if any(b in l.split(' & ')[0] for b in BODY)) + '\n\\bottomrule\\end{tabular}\n')

# ----------------------------------------------------------------------------- console summary
if __name__ == '__main__':
    print('mismatches:', json.dumps(out['mismatches'], indent=1, default=float))
    if out['mismatches']: sys.exit('FAILED: the paper quotes numbers that the archived results no longer give (listed above)')
    for k, h in H.items():
        if 'reduction_range' in h:
            print(f"{k:34s} paper[{h['paper']}] printed={h['printed_value']} wins={h['wins']}/{h['cells']} L={h['losses']} "
                  f"pooled_red={100*h['reduction_pooled']:.1f} splitmean={100*h['reduction_mean_of_splits']:.1f} "
                  f"range=[{100*h['reduction_range'][0]:.1f},{100*h['reduction_range'][1]:.1f}] gap={h['abs_gap_pct']:.2f}pp "
                  f"gaps={[round(x, 2) for x in h['abs_gap_per_split']]} byB={[round(100*h['reduction_per_budget'][B], 1) for B in BS]} "
                  f"loo={[round(100*x, 1) for x in h['reduction_leave_one_split_out']] if h['reduction_leave_one_split_out'] else None} B5share={None if h['share_of_gap_from_B5'] is None else round(h['share_of_gap_from_B5'], 2)} baseB={[round(x, 1) for x in h['base_mean_pct_per_budget'].values()]} "
                  f"wps={h['wins_per_split']} sign={None if h['sign_test'] is None else (h['sign_test']['pos'], round(h['sign_test']['p_two'], 4))} "
                  f"perm={None if h['perm_test'] is None else round(h['perm_test']['p_two'], 4)}")
        else:
            print(f"{k:34s} {h['paper']} printed={h['printed_value']} per_split={[round(100*x, 1) for x in h['per_split']]}")
    print(json.dumps(out['range_claims'], default=float))
