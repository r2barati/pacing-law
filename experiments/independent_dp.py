"""A second solver for the exact game, written independently of master_law.py (NumPy only). Used by verify_escalation.py and verify_forecasts.py.

Game of Eq. (1) of paper/pacing_law.tex:
  V_s(n,b) = min_q max{ (1-f(q)) V_{s-1}(n-1,b),  (1-q) V_s(n-1,b) + q V_s((n-d)_+, b-1) },
  V_{-1}(n-1,b) := n,  V_s(n,0) = (n-s)_+,  V_s(0,b) = 0.
ROC curves are concave piecewise-linear with knots (q_i, f_i) from (0,0) to (1,1).
"""
import numpy as np

TOL = 1e-12


class Roc:
    def __init__(self, knots):
        k = np.asarray(knots, float)
        assert k[0, 0] == 0 and k[0, 1] >= 0 and k[-1, 0] == 1 and k[-1, 1] == 1
        s = np.diff(k[:, 1]) / np.diff(k[:, 0])
        assert np.all(np.diff(s) <= 1e-12), "ROC not concave"
        self.k = k
        self.kappa = 1.0 / s[0] if s[0] > 0 else np.inf  # g'(0+) = 1/f'(0+)

    def f(self, q):
        return np.interp(q, self.k[:, 0], self.k[:, 1])

    def g(self, y):
        # inverse ROC: smallest q with f(q) >= y. f is strictly increasing up to the first knot with f=1.
        i = int(np.argmax(self.k[:, 1] >= 1 - 1e-15))
        return np.interp(y, self.k[:i + 1, 1], self.k[:i + 1, 0])


def linear():
    return Roc([[0, 0], [1, 1]])


def binary(alpha, beta):
    return Roc([[0, 0], [alpha, beta], [1, 1]])


def rational(a, K=200):
    # f(q) = (1+a) q / (1 + a q): concave, f'(0)=1+a (bounded likelihood ratio), sampled at K+1 knots
    q = np.linspace(0, 1, K + 1)
    return Roc(np.c_[q, (1 + a) * q / (1 + a * q)])


def minimax_step(roc, A, C, D):
    """Vectorised min_q max{(1-f(q))A, (1-q)C + qD} over q in [0,1] (A,C,D arrays, D>=C).
    Returns value, smallest minimiser qlo, largest minimiser qhi."""
    A, C, D = (np.asarray(x, float) for x in (A, C, D))
    best = np.full(A.shape, np.inf)
    cand = []
    k = roc.k
    for (q0, f0), (q1, f1) in zip(k[:-1], k[1:]):
        a0, a1 = A * (1 - f0), A * (1 - f1)
        w0, w1 = C + q0 * (D - C), C + q1 * (D - C)
        den = (a0 - w0) - (a1 - w1)
        s = np.where(np.abs(den) > 0, (a0 - w0) / np.where(np.abs(den) > 0, den, 1), 0.0)
        s = np.clip(s, 0, 1)
        for ss in (np.zeros_like(s), np.ones_like(s), s):
            val = np.maximum(a0 + ss * (a1 - a0), w0 + ss * (w1 - w0))
            best = np.minimum(best, val)
            cand.append(q0 + ss * (q1 - q0))
    # minimiser set is an interval [q1, q2]: q1 = min{q: (1-f(q))A <= best}, q2 = max{q: (1-q)C+qD <= best}
    tol = TOL * np.maximum(1.0, np.abs(best))
    lo = np.full(A.shape, 1.0)
    hi = np.zeros(A.shape)
    # dense check over candidate points plus exact segment solves
    for (q0, f0), (q1, f1) in zip(k[:-1], k[1:]):
        # smallest q in segment with A(1-f(q)) <= best+tol
        a0, a1 = A * (1 - f0), A * (1 - f1)
        ok0 = a0 <= best + tol
        okseg = a1 <= best + tol
        t = np.where(a0 - a1 > 0, (a0 - (best + tol)) / np.where(a0 - a1 > 0, a0 - a1, 1), 0.0)
        qa = np.where(ok0, q0, np.where(okseg, q0 + np.clip(t, 0, 1) * (q1 - q0), 1.0))
        lo = np.minimum(lo, qa)
    # second term linear in q on all of [0,1]
    slope = D - C
    q2 = np.where(slope > 0, (best + tol - C) / np.where(slope > 0, slope, 1), 1.0)
    hi = np.clip(q2, 0, 1)
    return best, lo, hi


def exact_dp(roc, T, Bmax, m, d=1):
    """V[s,n,b], QLO[s,n,b], QHI[s,n,b] for s=0..m, n=0..T, b=0..Bmax."""
    V = np.zeros((m + 1, T + 1, Bmax + 1))
    QLO = np.zeros_like(V)
    QHI = np.zeros_like(V)
    for n in range(1, T + 1):
        for s in range(m + 1):
            A = np.full(Bmax + 1, float(n)) if s == 0 else V[s - 1, n - 1].copy()
            C = V[s, n - 1]
            V[s, n, 0] = max(n - s, 0)
            if Bmax >= 1:
                D = V[s, max(n - d, 0), :-1]
                val, lo, hi = minimax_step(roc, A[1:], C[1:], D)
                V[s, n, 1:] = val
                QLO[s, n, 1:] = lo
                QHI[s, n, 1:] = hi
    return V, QLO, QHI
