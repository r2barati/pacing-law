"""Safe advice: follow any advised false-check rate as closely as possible while keeping the worst case at most a promised cap v.
State (j, n, b, slack) with cap v = V_j(n,b) + slack; feasible rates are q_lo <= q <= q_hi with
  q_lo = g((1 - v / V_{j-1}(n-1,b))_+),  q_hi = (v - V_j(n-1,b)) / (V_j(n-1,b-1) - V_j(n-1,b)).
Unused slack is carried forward; after an unchecked strike the cap becomes v/(1-f(q)). Slack lives on a grid and is rounded DOWN, which keeps the
guarantee. Everything below is exact on that grid (d=1)."""
import numpy as np
from master_law import f_of, g_of

def build(V, advice, roc, T, B, m, levels=28):
    S = np.concatenate([[0.], T*np.geomspace(1e-4, 1, levels-1)]); b = np.arange(B+1); Q = np.zeros((m+1, T+1, B+1, levels)); NX = np.zeros(Q.shape, np.int8); ST = np.zeros(Q.shape, np.int8)
    fl = lambda s: np.clip(np.searchsorted(S, s+1e-9*T, side='right')-1, 0, levels-1)
    for n in range(1, T+1):
        for j in range(m+1):
            C = np.full(B+1, float(n)) if j == 0 else V[j-1, n-1]; V0 = V[j, n-1]; V1 = np.concatenate([[0.], V0[:-1]]); v = V[j, n][:, None] + S[None]
            lo = g_of(roc, np.clip(1 - v/np.maximum(C, 1e-300)[:, None], 0, 1)); gap = (V1-V0)[:, None]
            hi = np.clip(np.where(gap > 1e-12, (v-V0[:, None])/np.where(gap > 1e-12, gap, 1), 1.), 0, 1); hi = np.maximum(hi, lo); q = np.clip(advice[n][:, None], lo, hi); q[0] = 0
            wait = (1-q)*V0[:, None] + q*np.where(b[:, None] > 0, V1[:, None], 0); f = f_of(roc, q); Q[j, n] = q; NX[j, n] = fl(v-wait)
            ST[j, n] = fl(np.where(f < 1-1e-12, v/np.maximum(1-f, 1e-12), T*2.) - C[:, None])
    return S, Q, NX, ST

def value(S, Q, NX, ST, det, T, B, m, pb=None):
    """Exact loss from every slack level at (m,T,B): adaptive adversary (pb None) stateless strikes at rate pb, or strikes with probability pb(j,n,h)."""
    W = np.zeros((m+1, T+1, B+1, len(S))); ix = np.arange(B+1)[:, None]
    for n in range(1, T+1):
        for j in range(m+1):
            q, h = (np.array(x, float) for x in det(Q[j, n])); q[0] = h[0] = 0; nx, st = NX[j, n], ST[j, n]
            C = float(n) if j == 0 else W[j-1, n-1][ix, st]; A = W[j, n-1][ix, nx]; B1 = np.where(ix > 0, W[j, n-1][np.maximum(ix-1, 0), nx], 0)
            a, w = (1-h)*C, (1-q)*A + q*B1; p = pb(j, n, h) if callable(pb) else pb; W[j, n] = np.maximum(a, w) if pb is None else p*a+(1-p)*w
    return W[m, T, B]
