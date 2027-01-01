"""Numerical check of two statements of the paper (d = 1).
A. Constant loss, any concave ROC f (Proposition 1):  (1-f(B/(T-m)))^(m+1) <= V_m(T,B) <= (1-f((B-K)_+/T))^(m+1) + 1/T,  K = sqrt(T ln T / 2).
   Also the exact example with 3 steps and 1 check: optimal rate 2/27 with one tolerated failure, 9/97 with none (rational arithmetic).
B. Against the formula q = g(1-phi_0(b/n)) with m = 0 (Proposition 2), waiting until the budget is gone and then striking is a best response."""
import json, sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from master_law import concave_roc, continuum, f_of, g_of, PERFECT
from exp_policy_gap import best_rate

def constant_game(T, B, m, roc):
    V = np.zeros((m+1, T+1, B+1))
    for n in range(1, T+1):
        for j in range(m+1):
            C = np.ones(B+1) if j == 0 else V[j-1, n-1]; A = V[j, n-1]; q = best_rate(C[1:], A[1:], A[:-1], roc)
            V[j, n, 0] = n > j; V[j, n, 1:] = np.maximum((1-f_of(roc, q))*C[1:], (1-q)*A[1:]+q*A[:-1])
    return V

def example():
    """Solve the 3-step example exactly: each branch is affine on a ROC segment, so the optimum is a knot or a crossing."""
    roc = [(F(0), F(0)), (F(1, 10), F(4, 5)), (F(1), F(1))]; V = {}; R = {}
    for j in (0, 1):
        for b in (0, 1): V[j, 0, b] = F(0)
    for n in (1, 2, 3):
        for j in (0, 1):
            V[j, n, 0] = F(n > j); c = V[j-1, n-1, 1] if j else F(1); a, s = V[j, n-1, 1], V[j, n-1, 0]; cand = []
            for (q0, f0), (q1, f1) in zip(roc, roc[1:]):
                k = (f1-f0)/(q1-q0); x = (c*(1-f0+k*q0)-a)/(s-a+c*k) if s-a+c*k else q0          # (1-f(q))c = (1-q)a+qs
                for q in {q0, q1, x} if q0 <= x <= q1 else {q0, q1}: cand.append((max((1-f0-k*(q-q0))*c, (1-q)*a+q*s), q))
            V[j, n, 1], R[j, n] = min(cand)
    return R[1, 3], R[0, 3]

rng = np.random.default_rng(0); rocs = [PERFECT, concave_roc([[.1, .8]]), concave_roc([[.05, .6], [.3, .9]])]+[concave_roc(np.sort(rng.random((4, 2)), 0)**[1, .4]) for _ in range(12)]
lo = up = -1.; viol = 0; gap = {}; wait = 0.
for T in (50, 200, 800):
    K = np.sqrt(.5*T*np.log(T)); b = np.arange(T//2+1)
    for i, roc in enumerate(rocs):
        V = constant_game(T, T//2, 3, roc)
        for m in range(4):
            L = (1-f_of(roc, np.minimum(b/(T-m), 1)))**(m+1); U = (1-f_of(roc, np.maximum(b-K, 0)/T))**(m+1)+1/T; lo = max(lo, (L-V[m, T]).max()); up = max(up, (V[m, T]-U).max())
            gap[T] = max(gap.get(T, 0), (V[m, T]-L).max())
assert lo < 1e-9 and up < 1e-9 and example() == (F(2, 27), F(9, 97))
T, B = 200, 60; n = np.arange(T+1)
for roc in rocs:
    rg, phi = continuum(0, roc); W = np.zeros(B+1); D = np.zeros(B+1)
    for k in n[1:]:
        ph = np.interp(np.arange(B+1)/k, rg, phi[0], right=0.); q = g_of(roc, 1-ph); q[0] = 0; h = f_of(roc, q); r = lambda X: np.r_[0., X[:-1]]
        W = np.maximum((1-h)*k, (1-q)*W+q*r(W)); D = (1-q)*D+q*r(D); D[0] = k; on = ph > 1e-9; wait = max(wait, ((W-D)[on]/T).max())
out = dict(lower_bound_violation=float(lo), upper_bound_violation=float(up), largest_gap_to_lower_bound={str(k): float(v) for k, v in gap.items()}, rocs=len(rocs), waiting_shortfall_share_of_T=float(wait))
(Path(__file__).parent/'outputs/constant_loss.json').write_text(json.dumps(out, indent=1)); print(out)
