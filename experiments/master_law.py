"""Master pacing law: exact finite games, continuum budget curves, best-response evaluation.

Game G_m(T,B;f,d): each step the defender runs a randomised score test (false-solve
rate q, hazard-solve rate f(q)); a solve costs 1 unit of a hard budget and protects
d consecutive steps. The adversary sees the budget and buffer, has m+1 hazards, and
is neutralised by the first solved hazard. An unsolved hazard burns one buffer unit;
at buffer 0 it costs the n remaining steps.
ROC curves are concave piecewise-linear, given by knots (q_i, f_i) from (0,0) to (1,1).
"""
import numpy as np

PERFECT = np.array([[0., 0.], [1., 1.]])


def concave_roc(points):
    """Least concave majorant of ROC points, including (0,0) and (1,1)."""
    pts = np.unique(np.vstack([points, [[0, 0], [1, 1]]]), axis=0)
    pts = np.array([[q, pts[pts[:, 0] == q, 1].max()] for q in np.unique(pts[:, 0])])
    hull = []
    for p in pts:
        while len(hull) > 1 and np.cross(hull[-1] - hull[-2], p - hull[-2]) >= -1e-15 if False else (
            len(hull) > 1 and (hull[-1][0]-hull[-2][0])*(p[1]-hull[-2][1]) - (hull[-1][1]-hull[-2][1])*(p[0]-hull[-2][0]) >= -1e-15):
            hull.pop()
        hull.append(p)
    return np.array(hull)


def calibrated_roc(calm, strike):
    """ROC the policies plan with, the score thresholds, and for each knot the index of the threshold that realises it.
    A finite threshold passed by k of the n0 calm calibration scores counts as false-check rate (k+1)/(n0+1), the usual
    conformal count: zero false alarms in a finite sample is not a false-alarm rate of zero. Only 'never check' (threshold
    +inf) sits at (0,0), so f(0)=0 as the theorems assume, and the threshold that runs is the one that was planned."""
    calm, strike = np.asarray(calm, float), np.asarray(strike, float); n0 = len(calm)
    thr = np.concatenate([[np.inf], np.unique(np.r_[calm, strike])[::-1], [-np.inf]])
    P0 = np.array([((calm >= t).sum() + 1) / (n0 + 1) for t in thr]); P0[0] = 0; P1 = np.array([(strike >= t).mean() for t in thr])
    roc = concave_roc(np.c_[P0, P1]); ix = np.array([int(np.argmin(abs(P0 - q) + abs(P1 - f))) for q, f in roc]); ix[0], ix[-1] = 0, len(thr) - 1
    return roc, thr, ix


def f_of(roc, q):
    return np.interp(q, roc[:, 0], roc[:, 1])


def g_of(roc, y):
    """Smallest false-solve rate achieving hazard-solve rate y (inverse ROC)."""
    k = int(np.argmax(roc[:, 1] >= 1 - 1e-12))  # drop flat tail so the inverse is well defined
    q, f = roc[:k + 1, 0], roc[:k + 1, 1]
    if f[0] == 0 and len(f) > 1 and q[1] == 0:   # vertical first segment
        q, f = q.copy(), f.copy()
    return np.interp(y, f, q)


def exact_game(T, B, m, roc=PERFECT, d=1):
    """Exact values V[j][n,b] and optimal false-solve rates Q[j][n,b], j=0..m. Every experiment uses this solver.
    Ties: ROC segments are scanned from q = 0 and a later one must lower the value by more than 1e-13, so near-ties take the
    smaller rate. Another rule gives the same value on the planning ROC but can give a different loss on other data."""
    V = np.zeros((m + 1, T + 1, B + 1)); Q = np.zeros_like(V)
    for j in range(m + 1):
        for n in range(1, T + 1):
            C = np.full(B + 1, float(n)) if j == 0 else V[j - 1, n - 1]
            A = V[j, n - 1]
            best, bq = np.maximum(C, A), np.zeros(B + 1)
            if B:
                C1, A1, B1 = C[1:], A[1:], V[j, max(n - d, 0), :-1]
                for (q0, f0), (q1, f1) in zip(roc, roc[1:]):
                    a0, a1 = C1 * (1 - f0), C1 * (1 - f1)
                    w0, w1 = A1 + q0 * (B1 - A1), A1 + q1 * (B1 - A1)
                    den = (a0 - w0) - (a1 - w1)
                    s = np.clip(np.where(den > 0, (a0 - w0) / np.where(den > 0, den, 1), 0), 0, 1)
                    val = np.maximum(a0 + s * (a1 - a0), w0 + s * (w1 - w0)); qq = q0 + s * (q1 - q0)
                    up = val < best[1:] - 1e-13
                    best[1:] = np.where(up, val, best[1:]); bq[1:] = np.where(up, qq, bq[1:])
            V[j, n], Q[j, n] = best, bq
    return V, Q


def continuum(m, roc=PERFECT, d=1, M=8000, K=3000):
    """phi_0..phi_m on a grid of r in [0, r_max] by forward integration of the budget curves
    db/dn = G(1 - v / U_{m-1}(n, b)), b(v) = 0,  G = g / (1 + (d-1) g)."""
    def G(y):
        q = g_of(roc, np.clip(y, 0, 1)); return q / (1 + (d - 1) * q)
    rg = np.linspace(0, float(G(1.0)), M + 1); prev = np.ones(M + 1); out = []
    vs = np.unique(np.concatenate([1 - np.linspace(0, .97, 900)**2, np.geomspace(1e-7, .06, 700)]))[::-1]
    u = np.linspace(0, 1, K + 1)
    for _ in range(m + 1):
        b = np.zeros(len(vs)); n = vs[:, None]**(1 - u)[None]
        def rhs(nn, bb): return G(1 - vs / np.maximum(nn * np.interp(bb / nn, rg, prev), 1e-300))
        for i in range(K):
            h = n[:, i + 1] - n[:, i]; k1 = rhs(n[:, i], b)
            b = b + h * (k1 + rhs(n[:, i + 1], b + h * k1)) / 2
        prev = np.interp(rg, b, vs, right=0.0); out.append(prev)
    return rg, out


def evaluate(policy, T, B, m, d=1, mode='adversarial'):
    """Exact loss of policy(j,n,b_array)->(calm solve rate, hazard solve rate).
    mode 'adversarial': best-responding adversary; 'uniform': m+1 hazards at uniform random steps."""
    # W[k][j]: k hazards left (uniform mode needs k; adversarial always has k=j+1)
    W = np.zeros((m + 1, T + 1, B + 1))
    for n in range(1, T + 1):
        for j in range(m + 1):
            q, h = policy(j, n, np.arange(B + 1)); q = np.array(q, float); h = np.array(h, float); q[0] = h[0] = 0
            C = float(n) if j == 0 else W[j - 1, n - 1]
            A = W[j, n - 1]; B1 = np.concatenate([[0.], W[j, max(n - d, 0), :-1]])
            atk = (1 - h) * C; wait = (1 - q) * A + q * B1
            if mode == 'adversarial':
                W[j, n] = np.maximum(atk, wait)
            else:
                pa = min(1., (j + 1) / n); W[j, n] = pa * atk + (1 - pa) * wait
    return W[m, T, B]
