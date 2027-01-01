"""Exact consistency-robustness frontier: minimise predicted loss subject to a worst-case cap (promised-value DP, m=0)."""
import json, sys
from pathlib import Path
import numpy as np
from master_law import *
def frontier(T, B, roc, prior, K=36, NQ=60):
    V, _ = exact_game(T, B, 0, roc); V = V[0]
    x = (np.arange(K+1)/K)**2; grid = lambda n, b: V[n, b] + x*(n - V[n, b])
    J = {(0, b): np.zeros(K+1) for b in range(B+1)}; tail = np.cumsum(prior[::-1])   # prior[t], t=T-n
    qs = np.unique(np.concatenate([np.linspace(0, 1, NQ), roc[:, 0]])); fs = f_of(roc, qs)
    for n in range(1, T+1):
        h = prior[T-n]/tail[n-1] if tail[n-1] > 0 else 0.
        for b in range(B+1):
            v = grid(n, b); 
            if b == 0: J[n, 0] = np.full(K+1, h*n + (1-h)*J[n-1, 0][-1]); continue
            vA = grid(n-1, b); jA = J[n-1, b]; vBg = grid(n-1, b-1); jB = J[n-1, b-1]
            # exact feasibility: add the minimax rate itself to the candidate set for each v
            q_need = g_of(roc, np.clip(1 - v/n, 0, 1)); Q = np.concatenate([np.repeat(qs[None], K+1, 0), q_need[:, None]], 1); F = np.concatenate([np.repeat(fs[None], K+1, 0), f_of(roc, q_need)[:, None]], 1)
            q = Q[:, :, None]; room = v[:, None, None] - (1-q)*vA[None, None]
            vB = np.where(q > 0, room/np.where(q > 0, q, 1), np.inf)
            okk = (n*(1-F)[:, :, None] <= v[:, None, None]+1e-9) & np.where(q > 0, vB >= vBg[0]-1e-9, room >= -1e-9)
            jb = np.interp(np.minimum(vB, vBg[-1]), vBg, jB) if vBg[-1] > vBg[0] else np.full(vB.shape, jB[0])
            val = h*(1-F)[:, :, None]*n + (1-h)*((1-q)*jA[None, None] + q*jb)
            j = np.where(okk, val, np.inf).reshape(K+1, -1).min(1)
            J[n, b] = np.minimum.accumulate(j)
    return (grid(T, B)/T).tolist(), (J[T, B]/T).tolist()
if __name__ == '__main__':
    T, B = 60, 6; t = np.arange(T); roc = np.array([[0, 0], [.1, .8], [1, 1.]])
    P = {'uniform': np.ones(T)/T, 'late': np.exp(-.5*((t-40)/4.)**2)}; P['late'] /= P['late'].sum()
    out = {}
    for rn, r in (('perfect', PERFECT), ('roc', roc)):
        pn = sys.argv[1]; out[rn] = frontier(T, B, r, P[pn]); c, j = map(np.array, out[rn])
        print(pn, rn, 'cap/minimax -> predicted loss:', [(round(a/c[0], 3), round(b, 4)) for a, b in zip(c[::3], j[::3])])
    json.dump(out, open(Path(__file__).parent/f'outputs/frontier_{sys.argv[1]}.json', 'w'))
