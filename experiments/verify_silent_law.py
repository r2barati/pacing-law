"""Usage: verify_silent_law.py lp M DET   (exact small games as LPs over full check/alert histories; no use of the law)
          verify_silent_law.py long        (exact loss of the law's policy at long horizons)"""
import sys, json
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from master_law import *
from silent_law import *
O = Path(__file__).parent/'outputs'; ALERT = (.1, .8); AROC = concave_roc(np.array([ALERT]))

def lp_value(T, B, m, alert):
    """Defender strategy = realisation weights over histories of (alert, check). W_j(h) = P0(h)-weighted adversary value with j buffers left.
    Calm weight x; a strike multiplies the chance of alert a by p1/p0 (likelihood ratio)."""
    A = [(a0, a1) for a0, a1 in ((ALERT[0], ALERT[1]), (1-ALERT[0], 1-ALERT[1]))] if alert else [(1., 1.)]
    rows, cols, vals, rhs, erows, ecols, evals, erhs = [], [], [], [], [], [], [], []; nv = 0; ne = 0; nr = 0
    def new(k):
        nonlocal nv; nv += k; return nv-k
    root = new(m+2); front = [(root, B)]       # node block: x, W_0..W_m ; x = defender's own realisation weight (nature's chance factored out)
    erows.append(0); ecols.append(root); evals.append(1.); erhs.append(1.); ne = 1
    for n in range(T, 0, -1):
        nxt = []
        for node, b in front:
            wait = [[] for _ in range(m+1)]; strike = [[] for _ in range(m+1)]
            for p0, p1 in A:
                kids = [(new(m+2), b)] + ([(new(m+2), b-1)] if b else [])
                for c, _ in kids: erows.append(ne); ecols.append(c); evals.append(1.)
                erows.append(ne); ecols.append(node); evals.append(-1.); erhs.append(0.); ne += 1
                for j in range(m+1):
                    wait[j] += [(c+1+j, p0) for c, _ in kids]; c = kids[0][0]
                    strike[j].append((c, p1*n) if j == 0 else (c+j, p1))
                nxt += kids
            for j in range(m+1):
                for terms in (wait[j], strike[j]):
                    for c, p in terms: rows.append(nr); cols.append(c); vals.append(p)
                    rows.append(nr); cols.append(node+1+j); vals.append(-1.); rhs.append(0.); nr += 1
        front = nxt
    c = np.zeros(nv); c[root+1+m] = 1
    s = linprog(c, A_ub=coo_matrix((vals, (rows, cols)), (nr, nv)), b_ub=rhs, A_eq=coo_matrix((evals, (erows, ecols)), (ne, nv)), b_eq=erhs, bounds=(0, None), method='highs')
    assert s.status == 0, s.message; return s.fun

if sys.argv[1] == 'lp':
    m, det = int(sys.argv[2]), sys.argv[3]; alert = det == 'alert'; roc = AROC if alert else PERFECT; tab = zeta(m, roc); out = []
    for T, B in ([(4, 1), (5, 1), (5, 2), (6, 1), (6, 2)] if alert else [(6, 1), (6, 2), (8, 2), (8, 3), (10, 1), (10, 3), (10, 5), (12, 2), (12, 4), (14, 3)]):
        z = lp_value(T, B, m, alert); V, Q = exact_game(T, B, m, roc); law = evaluate(silent_policy(tab, m, roc), T, B, m)
        W, Qs = silent_dp(T, B, m, roc); dp = evaluate(lambda j, n, b: (Qs[n, b], f_of(roc, Qs[n, b])), T, B, m); assert abs(dp - W[m, T, B]) < 1e-9
        fixed = min(evaluate(lambda j, n, b, k=k: (Q[k, n, b], f_of(roc, Q[k, n, b])), T, B, m) for k in range(m+1))
        out.append(dict(T=T, B=B, noticed=V[m, T, B], silent_exact=z, silent_dp=dp, law_policy=law, best_fixed_buffer=fixed, T_zeta=T*float(zeta_at(tab, B/T)))); print(m, det, {k: round(float(v), 4) for k, v in out[-1].items()}, flush=True)
        assert V[m, T, B]-1e-7 <= z <= min(law, fixed, dp)+1e-7
    (O/f'silent_lp_m{m}_{det}.json').write_text(json.dumps(out, indent=1))
else:
    out = []
    for det, roc in (('none', PERFECT), ('alert', AROC)):
        for d in ((1, 4) if det == 'none' else (1,)):
            for m in (1, 2):
                tab = zeta(m, roc, d)
                if det == 'none' and d == 1 and m == 1: print('closed form err', abs(zeta_at(tab, np.linspace(0, 1, 50)) - (1-np.sqrt(np.linspace(0, 1, 50)))**2).max())
                for r in (.1, .4):
                    row = dict(det=det, d=d, m=m, r_scaled=r, zeta=float(zeta_at(tab, r/d)), gap_over_sqrtT={}, loss={}, noticed={}, dp_gap_over_sqrtT={}, dp_loss={})
                    for T in (100, 400, 1600):
                        B = int(r*T/d); L = evaluate(silent_policy(tab, m, roc), T, B, m, d); row['loss'][T] = L/T; row['gap_over_sqrtT'][T] = (L-T*float(zeta_at(tab, B/T)))/np.sqrt(T)
                        D = silent_dp(T, B, m, roc, d)[0][m, T, B]; row['dp_loss'][T] = D/T; row['dp_gap_over_sqrtT'][T] = (D-T*float(zeta_at(tab, B/T)))/np.sqrt(T)
                        if T == 400: row['noticed'][T] = float(exact_game(T, B, m, roc, d)[0][m, T, B]/T)
                    out.append(row); print(json.dumps(row), flush=True)
    price = []
    for det, roc in (('none', PERFECT), ('alert', AROC)):       # T=200 numbers quoted in the paper
        for m in (1, 2):
            for B in (10, 20, 40):
                V, Q = exact_game(200, B, m, roc); price.append(dict(det=det, m=m, B=B, noticed=V[m, 200, B]/200, silent_dp=silent_dp(200, B, m, roc)[0][m, 200, B]/200,
                    best_fixed_buffer=min(evaluate(lambda j, n, b, k=k: (Q[k, n, b], f_of(roc, Q[k, n, b])), 200, B, m) for k in range(m+1))/200)); price[-1]['ratio'] = price[-1]['silent_dp']/price[-1]['noticed']; print(price[-1])
    (O/'silent_price.json').write_text(json.dumps(price, indent=1))
    (O/'silent_long.json').write_text(json.dumps(out, indent=1))
