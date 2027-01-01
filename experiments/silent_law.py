"""Silent-failure pacing law: the defender does NOT learn that a tolerated failure happened.
Budget curve: d beta/dn = G(1 - (v/n)^{1/(m+1)}), beta(v)=0, i.e. r = int_x^1 G(1-(x/u)^{1/(m+1)}) du defines zeta_m(r)=x."""
import numpy as np
from master_law import PERFECT, g_of

def zeta(m, roc=PERFECT, d=1, M=4000, K=4000):
    """Tabulated (r, zeta_m(r)), increasing in r. Substituting u = x^(1-s) keeps the kink at u=x on the grid."""
    x = np.unique(np.concatenate([np.geomspace(1e-9, .05, M//4), 1 - np.linspace(0, np.sqrt(.95), M)**2])); s = np.linspace(0, 1, K+1)
    r = np.empty_like(x)
    for i, xi in enumerate(x):
        u = xi**(1-s); y = 1 - xi**(s/(m+1)); q = g_of(roc, np.clip(y, 0, 1)); G = q/(1+(d-1)*q); r[i] = np.trapezoid(G, u)
    return r[::-1], x[::-1]

def zeta_at(tab, r):
    return np.interp(r, tab[0], tab[1], right=0.)

def silent_policy(tab, m, roc=PERFECT):
    """Feedback form: uses only (n, b), never the buffer."""
    from master_law import f_of
    def pol(j, n, b):
        q = g_of(roc, np.clip(1 - zeta_at(tab, b/n)**(1/(m+1)), 0, 1)); q = np.where(b >= n, 1., q); return q, f_of(roc, q)
    return pol

def silent_dp(T, B, m, roc=PERFECT, d=1):
    """Finite-horizon policy q[n,b] that never uses the buffer, with its EXACT worst-case loss W[j][n,b] for every hidden
    buffer level j. At each state one q is chosen to minimise the top level W_m; lower levels just follow that q."""
    from master_law import f_of
    W = np.zeros((m+1, T+1, B+1)); Q = np.zeros((T+1, B+1))
    grid = np.unique(np.concatenate([roc[:, 0], np.linspace(0, 1, 401), np.linspace(0, .05, 201)])); F = f_of(roc, grid)
    for n in range(1, T+1):
        S = np.stack([np.full(B+1, float(n)) if j == 0 else W[j-1, n-1] for j in range(m+1)]); A = W[:, n-1]
        C = np.concatenate([np.zeros((m+1, 1)), W[:, max(n-d, 0), :-1]], axis=1)
        top = np.maximum((1-F)[:, None]*S[m][None], (1-grid)[:, None]*A[m][None] + grid[:, None]*C[m][None])
        k = top.argmin(0); k[0] = 0; q, f = grid[k], F[k]; Q[n] = q
        W[:, n] = np.maximum((1-f)*S, (1-q)*A + q*C)
    return W, Q
