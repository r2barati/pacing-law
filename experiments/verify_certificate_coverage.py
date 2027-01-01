"""Coverage of the DKW certificate over random exchangeable splits (T=200,B=20,m=1). arg: dataset start stop"""
import json, sys
from pathlib import Path
import exp_detector_audit as X
from master_law import *
name, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); T, B, m = 200, 20, 1; rows = []
for seed in range(a, b):
    sc, yc, se, ye, _ = X.scores(name + '_pooled', seed); c0, c1 = X.tests(sc, yc); e0, e1 = X.tests(se, ye)
    thr = np.concatenate([[np.inf], np.unique(sc)[::-1], [-np.inf]]); F = lambda z: np.array([(z >= t).mean() for t in thr])
    P0, P1, E0, E1 = map(F, (c0, c1, e0, e1)); dl = .05
    L0 = np.minimum(1, P0 + np.sqrt(np.log(1/dl)/(2*len(c0)))); L1 = np.maximum(0, P1 - np.sqrt(np.log(1/dl)/(2*len(c1)))); L0[0] = L1[0] = 0; L0[-1] = L1[-1] = 1
    roc = concave_roc(np.c_[L0, L1]); ix = [0 if i == 0 else len(thr)-1 if i == len(roc)-1 else int(np.argmin(abs(L0-q)+abs(L1-f))) for i, (q, f) in enumerate(roc)]
    V, Q = exact_game(T, B, m, roc)
    act = evaluate(lambda j, n, b_: (np.interp(Q[j, n, b_], roc[:, 0], E0[ix]), np.interp(Q[j, n, b_], roc[:, 0], E1[ix])), T, B, m)
    rows.append([seed, float(V[m, T, B]/T), float(act/T)])
json.dump(rows, open(Path(__file__).parent/f'outputs/certificate_{name}_{a}.json', 'w')); r = np.array(rows)
print(name, a, b, 'coverage', (r[:, 2] <= r[:, 1]+1e-12).mean(), 'mean bound', r[:, 1].mean().round(4), 'mean realised', r[:, 2].mean().round(4))
