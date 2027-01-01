"""Oblivious hazards vs d-step protection: exact LP over distributions of schedules.
Schedules = paths in a (t,b) DAG; min v s.t. (T-t)*(1-P(t covered)) <= v for all t (attack at first covered step is caught)."""
import json, math
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from verify_master_law import closed
from master_law import exact_game
def obl(T, B, d):
    # flow variables: s[t,b] idle edge (t,b)->(t+1,b); c[t,b] call edge (t,b)->(min(t+d,T),b-1)
    S = lambda t, b: t*(B+1)+b; nS = T*(B+1); C = lambda t, b: nS+t*(B+1)+b; nv = 2*nS+1
    Ae, be = [], []
    inflow = {(t, b): {} for t in range(T+1) for b in range(B+1)}
    for t in range(T):
        for b in range(B+1):
            inflow[t+1, b][S(t, b)] = 1.
            if b: inflow[min(t+d, T), b-1][C(t, b)] = 1.
    from scipy.sparse import lil_matrix
    A = lil_matrix((T*(B+1), nv)); rhs = np.zeros(T*(B+1))
    for t in range(T):
        for b in range(B+1):
            i = t*(B+1)+b; A[i, S(t, b)] = 1; A[i, C(t, b)] += 1
            for k, w in inflow[t, b].items(): A[i, k] -= w
            rhs[i] = 1. if (t == 0 and b == B) else 0.
    U = lil_matrix((T, nv)); ub = np.zeros(T)
    for t in range(T):
        U[t, nv-1] = -1; ub[t] = -(T-t)
        for u in range(max(0, t-d+1), t+1):
            for b in range(1, B+1): U[t, C(u, b)] = -(T-t)
    bnd = [(0, 0) if (nS <= k < 2*nS and (k-nS) % (B+1) == 0) else (0, None) for k in range(nv)]
    c = np.zeros(nv); c[-1] = 1
    r = linprog(c, A_ub=U.tocsr(), b_ub=ub, A_eq=A.tocsr(), b_eq=rhs, bounds=bnd, method='highs'); assert r.status == 0
    return r.fun
rows = []
for d in (1, 2, 4, 8):
    for rho in (.25, .5, .75):
        T = 160; B = int(round(rho*T/d)); o = obl(T, B, d)/T; a = exact_game(T, B, 0, d=d)[0][0, T, B]/T
        rows.append(dict(d=d, rho=rho, oblivious_exact=o, oblivious_law=closed(rho, 1), adaptive_exact=a, adaptive_law=closed(rho/d, d)))
        print({k: round(v, 4) for k, v in rows[-1].items()}, flush=True)
json.dump(rows, open(Path(__file__).parent/'outputs/oblivious_adaptive.json', 'w'), indent=1)
