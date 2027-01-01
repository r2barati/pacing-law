"""Exact finite games and their limits.

Each step the defender runs a randomised score test: it checks a calm step with probability q and a strike with
probability f(q). A check costs one unit of a hard budget and protects d consecutive steps. The adversary sees the budget
and the buffer. A checked strike is caught; an unchecked one uses up one tolerated failure or, when none is left, costs
the n remaining steps. ROC curves are concave and piecewise linear, given by knots (q_i, f_i) from (0,0) to (1,1).
"""
import numpy as np

NO_DETECTOR = np.array([[0., 0.], [1., 1.]])


def concave_roc(points):
    """Least concave majorant of ROC points, with (0,0) and (1,1) added."""
    pts = np.vstack([np.asarray(points, float).reshape(-1, 2), [[0, 0], [1, 1]]])
    if ((pts < 0) | (pts > 1)).any():
        raise ValueError("ROC points must lie in [0, 1]")
    x = np.unique(pts[:, 0])
    hull = []
    for p in np.array([[q, pts[pts[:, 0] == q, 1].max()] for q in x]):
        while len(hull) > 1 and ((hull[-1][0] - hull[-2][0]) * (p[1] - hull[-2][1])
                                 - (hull[-1][1] - hull[-2][1]) * (p[0] - hull[-2][0])) >= -1e-15:
            hull.pop()
        hull.append(p)
    return np.array(hull)


def roc_from_scores(calm, strike, confidence=None):
    """Concave ROC from calibration scores (higher = more suspicious), and the threshold behind each knot.

    A threshold passed by k of the n calm scores counts as false-check rate (k+1)/(n+1), not k/n: no false alarm in a finite
    sample is not a false-alarm rate of zero. The curve therefore starts at (0, 0), as the theory assumes.
    With confidence=c the curve is lowered (DKW bound) so that, with probability at least c over the calibration sample,
    every threshold test does at least as well as the curve says."""
    calm, strike = np.asarray(calm, float).ravel(), np.asarray(strike, float).ravel()
    if not len(calm) or not len(strike):
        raise ValueError("need at least one calm and one strike score")
    if not (np.isfinite(calm).all() and np.isfinite(strike).all()):
        raise ValueError("scores must be finite")
    thr = np.concatenate([[np.inf], np.unique(np.concatenate([calm, strike]))[::-1], [-np.inf]])
    above = lambda s: 1 - np.searchsorted(np.sort(s), thr, side="left") / len(s)
    pts = np.c_[above(calm), above(strike)]
    if confidence is None:
        pts[1:-1, 0] = (pts[1:-1, 0] * len(calm) + 1) / (len(calm) + 1)
    else:
        if not 0 < confidence < 1:
            raise ValueError("confidence must lie strictly between 0 and 1")
        e0, e1 = (np.sqrt(np.log(2 / (1 - confidence)) / (2 * len(s))) for s in (calm, strike))
        pts[1:-1] = np.c_[np.minimum(pts[1:-1, 0] + e0, 1), np.maximum(pts[1:-1, 1] - e1, 0)]
    roc = concave_roc(pts)
    thr = thr[[int(np.argmin(np.abs(pts - k).sum(1))) for k in roc]]
    thr[0], thr[-1] = np.inf, -np.inf       # (0, 0) is "never check" and (1, 1) is "always check", also for scores never seen before
    return roc, thr


def f_of(roc, q):
    """Strike-check rate reached at false-check rate q."""
    return np.interp(q, roc[:, 0], roc[:, 1])


def g_of(roc, y):
    """Smallest false-check rate that reaches strike-check rate y."""
    k = int(np.argmax(roc[:, 1] >= 1 - 1e-12))
    q, f = roc[:k + 1, 0], roc[:k + 1, 1]
    return np.interp(y, f, q)


def _check_args(T, B, m, d):
    if any(int(x) != x for x in (T, B, m, d)) or T < 1 or B < 0 or m < 0 or d < 1:
        raise ValueError("need integers T >= 1, B >= 0, m >= 0, d >= 1")


def _best_rate(C, A, S, roc):
    """min over q of max{(1-f(q)) C, (1-q) A + q S}, entry by entry, with the first minimising q."""
    best, bq = np.maximum(C, A), np.zeros(len(C))
    for (q0, f0), (q1, f1) in zip(roc, roc[1:]):
        a0, a1, w0, w1 = C * (1 - f0), C * (1 - f1), A + q0 * (S - A), A + q1 * (S - A)
        den = (a0 - w0) - (a1 - w1)
        s = np.clip(np.where(den > 0, (a0 - w0) / np.where(den > 0, den, 1), 0), 0, 1)
        val, qq = np.maximum(a0 + s * (a1 - a0), w0 + s * (w1 - w0)), q0 + s * (q1 - q0)
        up = val < best - 1e-13
        best, bq = np.where(up, val, best), np.where(up, qq, bq)
    return best, bq


def exact_game(T, B, m, roc=NO_DETECTOR, d=1):
    """Values V[j][n, b] and optimal false-check rates Q[j][n, b]: j failures left to tolerate, n steps and b checks left."""
    _check_args(T, B, m, d)
    V = np.zeros((m + 1, T + 1, B + 1)); Q = np.zeros_like(V)
    for j in range(m + 1):
        for n in range(1, T + 1):
            C = np.full(B + 1, float(n)) if j == 0 else V[j - 1, n - 1]
            A = V[j, n - 1]
            V[j, n, 0] = max(C[0], A[0])
            V[j, n, 1:], Q[j, n, 1:] = _best_rate(C[1:], A[1:], V[j, max(n - d, 0), :-1], roc)
    return V, Q


def silent_game(T, B, m, roc=NO_DETECTOR, d=1):
    """Policy for a defender who is never told about tolerated failures: exact worst-case loss W[j][n, b] and rates Q[n, b].

    Each rate minimises the next step of the top level only, so the policy is good but not exactly optimal for m >= 1."""
    _check_args(T, B, m, d)
    W, Q = np.zeros((m + 1, T + 1, B + 1)), np.zeros((T + 1, B + 1))
    for n in range(1, T + 1):
        C = np.stack([np.full(B + 1, float(n)) if j == 0 else W[j - 1, n - 1] for j in range(m + 1)]); A = W[:, n - 1]
        S = np.concatenate([np.zeros((m + 1, 1)), W[:, max(n - d, 0), :-1]], axis=1)
        _, Q[n, 1:] = _best_rate(C[m, 1:], A[m, 1:], S[m, 1:], roc)
        f = f_of(roc, Q[n]); f[0] = 0                       # without budget nothing is checked, even if f(0) > 0
        W[:, n] = np.maximum((1 - f) * C, (1 - Q[n]) * A + Q[n] * S)
    return W, Q


def checks_needed(T, max_loss, m=0, roc=NO_DETECTOR, d=1, noticed=True):
    """Smallest budget B whose worst-case expected loss is at most max_loss steps."""
    _check_args(T, 0, m, d)
    if not max_loss >= 0:
        raise ValueError("max_loss must be at least 0")
    B = min(16, T)
    while True:
        v = (exact_game if noticed else silent_game)(T, B, m, roc, d)[0][m, T]
        ok = np.flatnonzero(v <= max_loss + 1e-9)
        if len(ok):
            return int(ok[0])
        B = min(2 * B, T)       # B = T always works: check every step


def law(m, roc=NO_DETECTOR, d=1, M=4000, K=1500):
    """Grid r and [phi_0(r), ..., phi_m(r)]; T * phi_m(B/T) is the leading-order value. phi = 0 beyond the last r."""
    _check_args(1, 0, m, d)

    def G(y):
        q = g_of(roc, np.clip(y, 0, 1))
        return q / (1 + (d - 1) * q)
    rg = np.linspace(0, float(G(1.0)), M + 1); prev = np.ones(M + 1); out = []
    vs = np.unique(np.concatenate([1 - np.linspace(0, .97, 900)**2, np.geomspace(1e-7, .06, 700)]))[::-1]
    n = vs[:, None]**(1 - np.linspace(0, 1, K + 1))[None]
    for _ in range(m + 1):
        b = np.zeros(len(vs))
        rhs = lambda nn, bb: G(1 - vs / np.maximum(nn * np.interp(bb / nn, rg, prev), 1e-300))
        for i in range(K):
            h = n[:, i + 1] - n[:, i]; k1 = rhs(n[:, i], b)
            b = b + h * (k1 + rhs(n[:, i + 1], b + h * k1)) / 2
        prev = np.interp(rg, b, vs, right=0.0); out.append(prev)
    return rg, out


def silent_law(m, roc=NO_DETECTOR, d=1, M=2000, K=2000):
    """Grid r and zeta_m(r), the limit value when the defender is never told about tolerated failures."""
    _check_args(1, 0, m, d)
    x = np.unique(np.concatenate([np.geomspace(1e-9, .05, M // 4), 1 - np.linspace(0, np.sqrt(.95), M)**2]))
    s = np.linspace(0, 1, K + 1); r = np.empty_like(x)
    for i, xi in enumerate(x):
        q = g_of(roc, np.clip(1 - xi**(s / (m + 1)), 0, 1))
        r[i] = np.trapezoid(q / (1 + (d - 1) * q), xi**(1 - s))
    return r[::-1], x[::-1]


def worst_case_loss(policy, T, B, m, d=1):
    """Exact loss of a policy against a best-responding adversary.

    policy(j, n, b) receives an array b of budgets and returns (calm check rate, strike check rate)."""
    _check_args(T, B, m, d)
    W = np.zeros((m + 1, T + 1, B + 1))
    for n in range(1, T + 1):
        for j in range(m + 1):
            q, h = (np.array(np.broadcast_to(x, B + 1), float) for x in policy(j, n, np.arange(B + 1)))
            q[0] = h[0] = 0
            C = float(n) if j == 0 else W[j - 1, n - 1]
            A, S = W[j, n - 1], np.concatenate([[0.], W[j, max(n - d, 0), :-1]])
            W[j, n] = np.maximum((1 - h) * C, (1 - q) * A + q * S)
    return float(W[m, T, B])
