"""Numerical sanity check of Lemma lem:reduction (the paper).

numpy only.  For small (n, b, m, d) and several concave ROC curves it checks:

  A. Eq. (1) by ternary search (the stage objective is convex in q).
  B. Stage saddle point: max_pi min_q = min_q max_pi at every state, so a Markov
     adversary that strikes with probability pi*(n,b,s) exists.
  C. Defender that randomises between two ROC operating points per state:
     DP over (q1, q2, lambda) on a grid never goes below Eq. (1), and comes within
     grid error of it.
  D. General defenders (history-dependent rates, a private type drawn at the start,
     a fresh private signal after every step standing for past scores / coins):
     exact worst case against an adversary that sees the public history, computed
     directly from the joint law (no averaging used).  Random defenders and a
     hill-climb never go below Eq. (1); the hill-climb approaches it.
  E. The same defenders against the Markov adversary pi* never go below Eq. (1),
     and (tiny instance) the best pure Markov adversary is at least Eq. (1).
"""
import itertools
import sys
import numpy as np

TOL = 1e-9


# ----------------------------------------------------------------- ROC curves
def roc_discrete(p0, p1):
    """Upper ROC of randomised tests for discrete calm law p0 and strike law p1."""
    p0, p1 = np.asarray(p0, float), np.asarray(p1, float)
    order = np.argsort(-(p1 / p0))
    xs = np.concatenate([[0.0], np.cumsum(p0[order])])
    ys = np.concatenate([[0.0], np.cumsum(p1[order])])
    return lambda q: np.interp(q, xs, ys)


ROCS = {
    "none f(q)=q": lambda q: np.asarray(q, float),
    "smooth 1-(1-q)^2": lambda q: 1 - (1 - np.asarray(q, float)) ** 2,
    "kinked (0,0)-(.2,.6)-(1,1)": lambda q: np.interp(q, [0, .2, 1], [0, .6, 1]),
    "discrete 3 scores": roc_discrete([.5, .3, .2], [.1, .3, .6]),
}


def ternary(h, lo=0.0, hi=1.0, it=200):
    for _ in range(it):
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if h(a) <= h(b):
            hi = b
        else:
            lo = a
    x = (lo + hi) / 2
    return h(x), x


# ----------------------------------------------------------------- Eq. (1)
class Bellman:
    def __init__(self, f, d):
        self.f, self.d, self.memo = f, d, {}

    def strike_cost(self, s, n, b):          # loss after an unchecked strike
        return float(n) if s == 0 else self.V(s - 1, n - 1, b)

    def V(self, s, n, b):
        if n <= 0:
            return 0.0
        key = (s, n, b)
        if key in self.memo:
            return self.memo[key][0]
        X = self.strike_cost(s, n, b)
        Y = self.V(s, n - 1, b)
        if b == 0:
            out = (max(X, Y), 0.0)
        else:
            Z = self.V(s, max(n - self.d, 0), b - 1)
            h = lambda q: max((1 - float(self.f(q))) * X, (1 - q) * Y + q * Z)
            grid = np.linspace(0, 1, 401)
            vals = [h(q) for q in grid]
            i = int(np.argmin(vals))
            out = ternary(h, grid[max(i - 1, 0)], grid[min(i + 1, 400)])
        self.memo[key] = out
        return out[0]

    def q(self, s, n, b):
        self.V(s, n, b)
        return self.memo[(s, n, b)][1]

    def stage(self, s, n, b):
        X = self.strike_cost(s, n, b)
        Y = self.V(s, n - 1, b)
        Z = self.V(s, max(n - self.d, 0), b - 1) if b > 0 else 0.0
        return X, Y, Z

    def pi_star(self, s, n, b):
        """Equilibrium strike probability of the stage game, and max-min value."""
        X, Y, Z = self.stage(s, n, b)
        if b == 0:
            return (1.0 if X >= Y else 0.0), max(X, Y)
        def inner(pi):  # min over (q, a<=f(q)); a=f(q) optimal since X>=0
            return ternary(lambda q: pi * (1 - float(self.f(q))) * X
                           + (1 - pi) * ((1 - q) * Y + q * Z))[0]
        val, pi = ternary(lambda p: -inner(p))
        return pi, -val


# ----------------------------------------------------------------- C: two points
def two_point_dp(f, d, T, B, m, step=0.02):
    """Eq. (1) with the defender mixing two operating points per state."""
    g = np.arange(0, 1 + 1e-12, step)
    Q1, Q2, L = np.meshgrid(g, g, g, indexing="ij")
    qbar = (L * Q1 + (1 - L) * Q2).ravel()
    abar = (L * f(Q1) + (1 - L) * f(Q2)).ravel()
    memo = {}
    def V(s, n, b):
        if n <= 0:
            return 0.0
        if (s, n, b) in memo:
            return memo[(s, n, b)]
        X = float(n) if s == 0 else V(s - 1, n - 1, b)
        Y = V(s, n - 1, b)
        if b == 0:
            v = max(X, Y)
        else:
            Z = V(s, max(n - d, 0), b - 1)
            v = float(np.min(np.maximum((1 - abar) * X, (1 - qbar) * Y + qbar * Z)))
        memo[(s, n, b)] = v
        return v
    return V, memo


# ----------------------------------------------------------------- D/E: general defenders
class Game:
    """Public tree.  Node = decision point with state (n, b, s).  Events:
    'n' wait & no check, 'c' wait & check, 'u' strike & unchecked."""

    def __init__(self, T, B, m, d):
        self.d, self.nodes = d, []
        self.root = self._build(T, B, m, 0)

    def _build(self, n, b, s, depth):
        if n <= 0:
            return None
        i = len(self.nodes)
        node = dict(n=n, b=b, s=s, depth=depth)
        self.nodes.append(node)
        node["n_child"] = self._build(n - 1, b, s, depth + 1)
        node["c_child"] = self._build(max(n - self.d, 0), b - 1, s, depth + 1) if b > 0 else None
        node["u_child"] = self._build(n - 1, b, s - 1, depth + 1) if s > 0 else None
        return i


class Defender:
    """Rates indexed by (public node, private memory).  Memory = (type z, signals);
    a fresh signal in {0..S-1} (uniform) is drawn after each step."""

    def __init__(self, game, f, K, S, rng, init=None):
        self.g, self.f, self.K, self.S = game, f, K, S
        self.q, self.slack = [], []
        for nd in game.nodes:
            size = K * S ** nd["depth"]
            if nd["b"] == 0:
                q = np.zeros(size)
            elif init is not None:
                q = np.full(size, init(nd))
            else:
                q = rng.random(size) ** rng.choice([0.3, 1, 3])
            self.q.append(q)
            self.slack.append(np.ones(size))      # a = slack * f(q), slack in [0,1]

    def a(self, i):
        return self.slack[i] * self.f(self.q[i])

    def expand(self, mass):
        return np.repeat(mass, self.S) / self.S


def worst_case(D, pz):
    """sup over adversaries seeing the public history, computed from the joint law."""
    g = D.g
    def W(i, mass):
        if i is None:
            return 0.0
        nd = g.nodes[i]
        q, a = D.q[i], D.a(i)
        if nd["s"] == 0:
            strike = nd["n"] * float(np.sum(mass * (1 - a)))
        else:
            strike = W(nd["u_child"], D.expand(mass * (1 - a)))
        wait = W(nd["n_child"], D.expand(mass * (1 - q)))
        if nd["c_child"] is not None:
            wait += W(nd["c_child"], D.expand(mass * q))
        return max(strike, wait)
    return W(g.root, np.asarray(pz, float))


def vs_markov(D, pz, act):
    """Expected loss against a Markov adversary: act(n,b,s) = strike probability."""
    g = D.g
    def E(i, mass):
        if i is None:
            return 0.0
        nd = g.nodes[i]
        q, a = D.q[i], D.a(i)
        p = act(nd["n"], nd["b"], nd["s"])
        if nd["s"] == 0:
            strike = nd["n"] * float(np.sum(mass * (1 - a)))
        else:
            strike = E(nd["u_child"], D.expand(mass * (1 - a))) if p > 0 else 0.0
        wait = 0.0
        if p < 1:
            wait = E(nd["n_child"], D.expand(mass * (1 - q)))
            if nd["c_child"] is not None:
                wait += E(nd["c_child"], D.expand(mass * q))
        return p * strike + (1 - p) * wait
    return E(g.root, np.asarray(pz, float))


def hill_climb(D, pz, rng, iters, objective=None):
    """Greedy random search on the defender's rates; accepts non-worsening moves."""
    obj = objective or (lambda: worst_case(D, pz))
    best = obj()
    idx = [i for i, nd in enumerate(D.g.nodes) if nd["b"] > 0]
    for t in range(iters):
        i = idx[rng.integers(len(idx))]
        old = D.q[i].copy()
        scale = 0.2 * (1 - t / iters) + 0.002
        if rng.random() < 0.5:   # move one entry
            j = rng.integers(old.size)
            D.q[i][j] = np.clip(old[j] + scale * rng.standard_normal(), 0, 1)
        else:                    # move the whole node
            D.q[i] = np.clip(old + scale * rng.standard_normal()
                             + 0.3 * scale * rng.standard_normal(old.size), 0, 1)
        v = obj()
        if v <= best:
            best = v
        else:
            D.q[i] = old
    return best


def markov_losses(D, pz, states):
    """Loss against every pure Markov adversary sigma in {0,1}^states (1 = strike),
    from the defender's path weights; returns a vector over all 2^|states| sigmas."""
    sidx = {st: k for k, st in enumerate(states)}
    terms = []            # (weight, [(state index, required action)])
    g = D.g
    def walk(i, mass, cons):
        if i is None:
            return
        nd = g.nodes[i]
        k = sidx[(nd["n"], nd["b"], nd["s"])]
        q, a = D.q[i], D.a(i)
        if nd["s"] == 0:
            terms.append((nd["n"] * float(np.sum(mass * (1 - a))), cons + [(k, 1)]))
        else:
            walk(nd["u_child"], D.expand(mass * (1 - a)), cons + [(k, 1)])
        walk(nd["n_child"], D.expand(mass * (1 - q)), cons + [(k, 0)])
        if nd["c_child"] is not None:
            walk(nd["c_child"], D.expand(mass * q), cons + [(k, 0)])
    walk(g.root, np.asarray(pz, float), [])
    if not hasattr(D, "_sig"):
        D._sig = np.array(list(itertools.product([0, 1], repeat=len(states))), dtype=bool)
    sig = D._sig
    w = np.array([t[0] for t in terms])
    ok = np.ones((sig.shape[0], len(terms)), dtype=bool)
    for j, (_, cons) in enumerate(terms):
        for (k, act) in cons:
            ok[:, j] &= (sig[:, k] == bool(act))
    return ok @ w


# ----------------------------------------------------------------- main
def main():
    rng = np.random.default_rng(0)
    cases = [(5, 2, 0, 1), (5, 2, 1, 1), (6, 2, 1, 2), (6, 3, 1, 1), (5, 2, 2, 1)]
    ok = True
    print("A/B: Eq.(1) value and stage saddle point")
    for name, f in ROCS.items():
        for (T, B, m, d) in cases:
            bm = Bellman(f, d)
            V = bm.V(m, T, B)
            gap = 0.0
            for (s, n, b) in list(bm.memo):
                pi, mm = bm.pi_star(s, n, b)
                gap = max(gap, abs(mm - bm.V(s, n, b)))
            ok &= gap < 1e-6
            print(f"  {name:28s} T={T} B={B} m={m} d={d}: V={V:.6f}  max|maxmin-minmax|={gap:.1e}")

    print("C: two ROC operating points per state (grid step 0.02)")
    for name, f in ROCS.items():
        for (T, B, m, d) in cases[:3]:
            V = Bellman(f, d).V(m, T, B)
            V2f, memo2 = two_point_dp(f, d, T, B, m)
            V2 = V2f(m, T, B)
            bm = Bellman(f, d); bm.V(m, T, B)
            below = min(memo2[k] - bm.V(*k) for k in memo2)
            ok &= below > -TOL
            print(f"  {name:28s} T={T} B={B} m={m} d={d}: V={V:.6f}  V_2pt(grid)={V2:.6f}  "
                  f"min over states (V_2pt - V) = {below:.2e}")

    print("D/E: general defenders (private type K, fresh private signal S per step)")
    for name, f in ROCS.items():
        for (T, B, m, d) in [(5, 2, 1, 1), (5, 2, 0, 2), (4, 2, 1, 1)]:
            bm = Bellman(f, d)
            V = bm.V(m, T, B)
            game = Game(T, B, m, d)
            pis = {(n, b, s): bm.pi_star(s, n, b)[0]
                   for (n, b, s) in {(nd["n"], nd["b"], nd["s"]) for nd in game.nodes}}
            act = lambda n, b, s: pis[(n, b, s)]
            K, S = 2, 2
            pz = np.array([0.5, 0.5])
            # the per-state defender attains V
            Dstar = Defender(game, f, K, S, rng, init=lambda nd: bm.q(nd["s"], nd["n"], nd["b"]))
            vstar = worst_case(Dstar, pz)
            ok &= abs(vstar - V) < 1e-6
            rnd_wc, rnd_mk = [], []
            for _ in range(200):
                D = Defender(game, f, K, S, rng)
                if rng.random() < 0.3:
                    for i in range(len(D.slack)):
                        D.slack[i] = rng.random(D.slack[i].size)
                rnd_wc.append(worst_case(D, pz))
                rnd_mk.append(vs_markov(D, pz, act))
            # hill-climb from random starts and from perturbed D*
            hc = []
            for start in range(3):
                D = Defender(game, f, K, S, rng)
                hc.append(hill_climb(D, pz, rng, 1500))
            Dp = Defender(game, f, K, S, rng, init=lambda nd: bm.q(nd["s"], nd["n"], nd["b"]))
            for i in range(len(Dp.q)):
                if game.nodes[i]["b"] > 0:
                    Dp.q[i] = np.clip(Dp.q[i] + 0.05 * rng.standard_normal(Dp.q[i].size), 0, 1)
            hc.append(hill_climb(Dp, pz, rng, 1500))
            mk_hc = vs_markov(Dp, pz, act)
            lo_wc, lo_mk = min(rnd_wc) - V, min(rnd_mk + [mk_hc]) - V
            ok &= lo_wc > -TOL and lo_mk > -TOL and min(hc) > V - TOL
            print(f"  {name:28s} T={T} B={B} m={m} d={d}: V={V:.6f}  D*={vstar:.6f}  "
                  f"random: min(wc-V)={lo_wc:.3e}, min(vs pi* - V)={lo_mk:.3e};  "
                  f"hill-climb best={min(hc):.6f} (best-V={min(hc)-V:.2e})")

    print("E': defenders tuned against the best pure Markov adversary (brute force over all of them)")
    for (name, f), (T, B, m, d) in itertools.product(ROCS.items(), [(4, 1, 1, 1), (4, 2, 0, 1), (4, 1, 0, 2)]):
        bm = Bellman(f, d)
        V = bm.V(m, T, B)
        game = Game(T, B, m, d)
        states = sorted({(nd["n"], nd["b"], nd["s"]) for nd in game.nodes})
        pz = np.array([.5, .5])
        res = []
        for start in range(4):
            if start == 0:
                D = Defender(game, f, 2, 2, rng, init=lambda nd: bm.q(nd["s"], nd["n"], nd["b"]))
                v0 = float(np.max(markov_losses(D, pz, states)))
                ok &= abs(v0 - V) < 1e-6
            else:
                D = Defender(game, f, 2, 2, rng)
            res.append(hill_climb(D, pz, rng, 1500,
                                  objective=lambda D=D: float(np.max(markov_losses(D, pz, states)))))
        gap = min(res) - V
        ok &= gap > -TOL
        print(f"  {name:28s} T={T} B={B} m={m} d={d}: {len(states)} states, V={V:.6f}, "
              f"D* vs best Markov={v0:.6f}; tuned min of max_sigma loss - V = {gap:.3e} "
              f"(random starts: {min(res[1:]) - V:.3e})")

    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
