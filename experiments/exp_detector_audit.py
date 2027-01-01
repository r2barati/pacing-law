"""Real-data audit budgets: a learned injection/jailbreak detector triages expensive audits.
Policies are built from a calibration split; losses are EXACT best-response values computed
on the untouched official test split (no Monte Carlo)."""
import json, sys
from pathlib import Path
import numpy as np, pandas as pd
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.linear_model import LogisticRegression
from sklearn.pipeline import make_pipeline
from sklearn.model_selection import train_test_split
from sklearn.metrics import roc_auc_score
from master_law import *
from silent_law import silent_dp
D = Path(__file__).parent / 'data/detector'

def load(name):
    if name == 'deepset':
        a, b = (pd.read_parquet(D / f'ds_{s}.parquet') for s in ('tr', 'te')); return (a.text, a.label.values), (b.text, b.label.values)
    a, b = (pd.read_csv(D / f'jb_{s}.csv.xz') for s in ('tr', 'te'))
    return (a.prompt, (a.type == 'jailbreak').values * 1), (b.prompt, (b.type == 'jailbreak').values * 1)

def scores(name, seed):
    if name.startswith('neural'):   # fixed pretrained detector: no fitting, calibration = all non-test data
        a, b = (pd.read_parquet(D / f'ds_{x}.parquet') for x in ('tr', 'te')); df = pd.concat([a, b], ignore_index=True)
        z = np.array(json.load(open(D / 'neural_scores.json'))); y = df.label.values; u = ~df.text.duplicated().values
        if name.endswith('_pooled'): c, e = train_test_split(np.flatnonzero(u), test_size=.3, random_state=1000+seed, stratify=y[u])
        else: i = np.flatnonzero(u); c, e = i[i < len(a)], i[i >= len(a)]
        return z[c], y[c], z[e], y[e], int((~u).sum())
    pooled = name.endswith('_pooled'); (Xa, ya), (Xe, ye) = load(name.replace('_pooled', ''))
    if pooled:   # exchangeable control: pool official splits, de-duplicate, re-split at random
        X = pd.concat([pd.Series(Xa), pd.Series(Xe)], ignore_index=True); y = np.r_[ya, ye]; u = ~X.duplicated().values
        Xa, Xe, ya, ye = train_test_split(X[u], y[u], test_size=.3, random_state=1000+seed, stratify=y[u])
    seen = set(Xa); keep = np.array([x not in seen for x in Xe]); Xe, ye = Xe[keep], ye[keep]  # drop exact train/test duplicates
    Xf, Xc, yf, yc = train_test_split(Xa, ya, test_size=.4, random_state=seed, stratify=ya)
    clf = make_pipeline(TfidfVectorizer(ngram_range=(1, 2), sublinear_tf=True, min_df=2), LogisticRegression(C=10, max_iter=2000)).fit(Xf, yf)
    return clf.decision_function(Xc), yc, clf.decision_function(Xe), ye, int((~keep).sum())

def tests(s, y, hard=1.0):
    """hazard scores restricted to the hardest (lowest-scoring) fraction."""
    h = np.sort(s[y == 1]); return s[y == 0], h[:max(1, int(np.ceil(hard * len(h))))]

def run(name, seed, T=200):
    sc, yc, se, ye, dup = scores(name, seed)
    c0, c1 = tests(sc, yc); thr = np.concatenate([[np.inf], np.unique(sc)[::-1], [-np.inf]])
    P0 = np.array([(c0 >= t).mean() for t in thr]); P1 = np.array([(c1 >= t).mean() for t in thr])
    roc, thr_, idx = calibrated_roc(c0, c1); _, c1r = tests(sc, yc, .25); roc_r, thr_r, idx_r = calibrated_roc(c0, c1r)
    dl = .05; e0c, e1c = np.sqrt(np.log(1/dl)/(2*len(c0))), np.sqrt(np.log(1/dl)/(2*len(c1)))
    L0, L1 = np.minimum(1, P0 + e0c), np.maximum(0, P1 - e1c); L0[0] = L1[0] = 0; L0[-1] = L1[-1] = 1; roc_c = concave_roc(np.c_[L0, L1])
    def knots(roc_, X, Y): return [0 if i == 0 else len(thr)-1 if i == len(roc_)-1 else int(np.argmin(abs(X-q)+abs(Y-f))) for i, (q, f) in enumerate(roc_)]
    out = {'auc_test': roc_auc_score(ye, se), 'dropped_duplicates': dup, 'n_test': len(ye), 'rows': []}
    a_i = int(np.argmin(abs(P0 - .1)))     # split baseline: alert operating point at ~10% FPR
    al, be = max(P0[a_i], 1e-3), P1[a_i]
    games = {(m, B): (exact_game(T, B, m, roc), exact_game(T, B, m, roc_r), exact_game(T, B, m, roc_c), exact_game(T, B, m), silent_dp(T, B, m, roc)[1]) for m in (0, 1, 2) for B in (5, 10, 20, 40)}
    for hard in (1., .5, .25):
        e0, e1 = tests(se, ye, hard)
        E0 = np.array([(e0 >= t).mean() for t in thr]); E1 = np.array([(e1 >= t).mean() for t in thr])
        def test_fn(roc_, t_):
            X0, X1 = (np.array([(e >= t).mean() for t in t_]) for e in (e0, e1)); return lambda q: (np.interp(q, roc_[:, 0], X0), np.interp(q, roc_[:, 0], X1))
        det, det_r = test_fn(roc, thr_[idx]), test_fn(roc_r, thr_r[idx_r])
        ic = knots(roc_c, L0, L1); det_c = lambda q: (np.interp(q, roc_c[:, 0], E0[ic]), np.interp(q, roc_c[:, 0], E1[ic]))
        for m in (0, 1, 2):
            for B in (5, 10, 20, 40):
                (V, Q), (_, Qr), (Vc, Qc), (_, Qb), Qs = games[m, B]
                pol = {'SilentLaw': lambda j, n, b: det(Qs[n, b]), 'MasterLaw': lambda j, n, b: det(Q[j, n, b]),
                       'MasterLaw-Certified': lambda j, n, b: det_c(Qc[j, n, b]),
                       'MasterLaw-Robust': lambda j, n, b: det_r(Qr[j, n, b]),
                       'BufferBlind': lambda j, n, b: det(Q[0, n, b]),
                       'DetectorBlind': lambda j, n, b: (Qb[j, n, b],) * 2,
                       'UniformPace+Det': lambda j, n, b: det(np.minimum(1, b / n)),
                       'FixedThreshold': lambda j, n, b: det(np.full(len(b), B / T)),
                       'AlertGreedy': lambda j, n, b: (np.full(len(b), E0[a_i]), np.full(len(b), E1[a_i])),
                       'UniformRandom': lambda j, n, b: (np.minimum(1, b / n),) * 2}
                for k, p in pol.items():
                    out['rows'].append(dict(policy=k, hard=hard, m=m, B=B, adv=evaluate(p, T, B, m) / T, unif=evaluate(p, T, B, m, mode='uniform') / T))
                out['rows'].append(dict(policy='CertifiedBound', hard=hard, m=m, B=B, adv=Vc[m, T, B] / T, unif=None))
                out['rows'].append(dict(policy='CalibratedValue', hard=hard, m=m, B=B, adv=V[m, T, B] / T, unif=None))
    return out

if __name__ == '__main__':
    name, seeds = sys.argv[1], [int(x) for x in sys.argv[2].split(',')]
    res = {s: run(name, s) for s in seeds}
    json.dump(res, open(Path(__file__).parent / f'outputs/detector_audit_{name}_{sys.argv[2].replace(",", "-")}.json', 'w'), indent=0)
    df = pd.concat([pd.DataFrame(r['rows']).assign(seed=s) for s, r in res.items()])
    print(name, 'AUC', [round(r['auc_test'], 3) for r in res.values()], 'dups', res[seeds[0]]['dropped_duplicates'], 'ntest', res[seeds[0]]['n_test'])
    for c in ('adv', 'unif'):
        print(c); print(df[df.B.isin([10, 20])].pivot_table(index='policy', columns=['hard', 'm', 'B'], values=c).round(3).to_string())
