"""Forecasts of the attack time (Proposition 4): the best loss under a forecast, given a cap on the worst case. m=0, d=1.
(1) Brute force on tiny cases: enumerate every policy TREE (a false-check rate q from a grid at every node of the
    check history with budget left), compute its worst-case loss against an adaptive adversary by enumerating ALL
    adversary pure strategies (strike/wait at each node), and its forecast loss directly. Compare with the
    recursive formulas used in Prop. 4's proof: worst = max{(1-f)n, (1-q)w0 + q w1}, forecast = h(1-f)n + (1-h)[...].
(2) Frontier: min forecast s.t. worst <= v from brute force (grid trees) vs a fine-grid evaluation of the J recursion.
(3) Convexity of the brute-force frontier in v.
"""
import itertools, json
from pathlib import Path
import numpy as np
import independent_dp as C


def nodes_of(T, B):
    """Nodes = check histories h (tuples of 0/1) of length t < T; budget left = B - sum(h)."""
    out = []
    for t in range(T):
        for h in itertools.product((0, 1), repeat=t):
            if sum(h) <= B:
                out.append(h)
    return out


def evaluate(T, B, roc, prior, qmap):
    """Direct evaluation of one tree. qmap: dict node->q (q=0 forced where budget is 0)."""
    nodes = nodes_of(T, B)
    reach = {(): 1.0}
    for h in nodes:
        q = qmap[h] if sum(h) < B else 0.0
        if len(h) + 1 < T:
            reach[h + (0,)] = reach.get(h + (0,), 0) + reach[h] * (1 - q)
            if sum(h) + 1 <= B:
                reach[h + (1,)] = reach.get(h + (1,), 0) + reach[h] * q
    loss_at = {h: (1 - float(roc.f(qmap[h] if sum(h) < B else 0.0))) * (T - len(h)) for h in nodes}
    # forecast: strike at elapsed t with prob prior[t], independent of the defender
    fc = sum(prior[len(h)] * reach[h] * loss_at[h] for h in nodes)
    # worst case: all adversary pure strategies = subsets S of nodes where it strikes (first strike on path counts)
    idx = {h: i for i, h in enumerate(nodes)}
    best = 0.0
    for mask in range(1 << len(nodes)):
        tot = 0.0
        for h in nodes:
            if mask >> idx[h] & 1:
                # first strike node on this path?
                if all(not (mask >> idx[h[:k]] & 1) for k in range(len(h))):
                    tot += reach[h] * loss_at[h]
        best = max(best, tot)
    return best, fc


def recursive(T, B, roc, prior, qmap):
    """Worst case and forecast by the recursions of Prop. 4's proof (h_n = conditional strike prob)."""
    tail = np.cumsum(prior[::-1])[::-1]     # tail[t] = P(strike at elapsed >= t)

    def rec(h):
        t = len(h); n = T - t
        if t == T:
            return 0.0, 0.0
        q = qmap[h] if sum(h) < B else 0.0
        f = float(roc.f(q))
        hn = prior[t] / tail[t] if tail[t] > 0 else 0.0
        w0, F0 = rec(h + (0,))
        if sum(h) < B:
            w1, F1 = rec(h + (1,))
        else:
            w1, F1 = 0.0, 0.0
        w = max((1 - f) * n, (1 - q) * w0 + q * w1)
        F = hn * (1 - f) * n + (1 - hn) * ((1 - q) * F0 + q * F1)
        return w, F
    w, F = rec(())
    return w, F * tail[0]   # rec gives forecast conditional on a strike eventually coming at elapsed >= 0


def brute(T, B, roc, prior, grid):
    nodes = [h for h in nodes_of(T, B) if sum(h) < B]
    pairs = []; maxdw = 0.0; maxdf = 0.0
    for qs in itertools.product(grid, repeat=len(nodes)):
        qmap = dict(zip(nodes, qs))
        for h in nodes_of(T, B):
            qmap.setdefault(h, 0.0)
        w, F = evaluate(T, B, roc, prior, qmap)
        w2, F2 = recursive(T, B, roc, prior, qmap)
        maxdw = max(maxdw, abs(w - w2)); maxdf = max(maxdf, abs(F - F2))
        pairs.append((w, F))
    return np.array(pairs), maxdw, maxdf


def j_fine(T, B, roc, prior, NV=301, NQ=201):
    """Fine-grid evaluation of Prop. 4's recursion. J[n][b] on cap grid between V_0(n,b) and n.
    Caps for continuations: v0 on the grid of (n-1,b); v1 solved exactly, J at v1 by linear interpolation
    (an upper bound when J is convex). Returns caps and J at (T,B)."""
    V, _, _ = C.exact_dp(roc, T, B, 0, 1); V = V[0]
    tail = np.cumsum(prior[::-1])[::-1]
    grid = lambda n, b: np.linspace(V[n, b], max(n, V[n, b]), NV)
    J = {(0, b): (np.zeros(NV), np.zeros(NV)) for b in range(B + 1)}
    for n in range(1, T + 1):
        t = T - n; hn = prior[t] / tail[t] if tail[t] > 0 else 0.0
        for b in range(B + 1):
            caps = grid(n, b)
            if b == 0:
                J[n, 0] = (caps, np.full(NV, hn * n + (1 - hn) * J[n - 1, 0][1][-1])); continue
            c0, j0 = J[n - 1, b]; c1, j1 = J[n - 1, b - 1]
            # q grid plus, for every cap, the least rate meeting the strike constraint (so caps down to V_0 are feasible)
            qneed = roc.g(np.clip(1 - caps / n, 0, 1))
            qs = np.unique(np.r_[np.linspace(0, 1, NQ), roc.k[:, 0], qneed])
            j1 = np.where(np.isfinite(j1), j1, 1e300)
            best = np.full(NV, np.inf)
            for q in qs:
                f = float(roc.f(q))
                room = caps[:, None] - (1 - q) * c0[None, :]          # (NV, NV0)
                ok = ((1 - f) * n <= caps + 1e-9)[:, None] * np.ones_like(room, bool)
                if q > 0:
                    v1 = room / q
                    ok &= v1 >= c1[0] - 1e-9
                    jj = np.interp(np.minimum(v1, c1[-1]), c1, j1)
                else:
                    ok &= room >= -1e-9
                    jj = np.zeros_like(room)
                val = hn * (1 - f) * n + (1 - hn) * ((1 - q) * j0[None, :] + q * jj)
                best = np.minimum(best, np.where(ok, val, np.inf).min(1))
            best = np.minimum.accumulate(best)
            J[n, b] = (caps, best)
    caps, j = J[T, B]
    return caps, j * tail[0]


def frontier_from_pairs(pairs, vs):
    return np.array([pairs[pairs[:, 0] <= v + 1e-9, 1].min() if (pairs[:, 0] <= v + 1e-9).any() else np.inf for v in vs])


def main():
    rng = np.random.default_rng(0)
    out = {'direct_vs_recursive': {}, 'frontier': {}}
    cases = [('none', C.linear()), ('binary(.2,.7)', C.binary(.2, .7))]
    priors = lambda T: {'late': np.r_[.1, .2, .7, np.zeros(max(0, T - 3))][:T], 'uniform': np.ones(T) / T}
    # Part 1: random trees with continuous q, direct (all adversary pure strategies) vs recursive
    for T, B in ((3, 1), (3, 2), (4, 1), (4, 2)):
        for pn, prior in priors(T).items():
            prior = prior / prior.sum()
            for rn, roc in cases:
                dw = df = 0.0; N = 400
                for _ in range(N):
                    qmap = {h: (rng.random() if rng.random() > .2 else rng.choice([0., 1.])) for h in nodes_of(T, B)}
                    w, F = evaluate(T, B, roc, prior, qmap); w2, F2 = recursive(T, B, roc, prior, qmap)
                    dw = max(dw, abs(w - w2)); df = max(df, abs(F - F2))
                key = f'T={T} B={B} prior={pn} roc={rn}'
                out['direct_vs_recursive'][key] = dict(trees=N, max_abs_worst=dw, max_abs_forecast=df)
                print(key, out['direct_vs_recursive'][key], flush=True)
    # Part 2: frontier from all grid trees (recursive evaluation, validated above) vs fine-grid J recursion
    for T, B, grid in ((3, 1, np.linspace(0, 1, 41)), (3, 2, np.linspace(0, 1, 9)), (4, 1, np.linspace(0, 1, 11))):
        for pn, prior in priors(T).items():
            prior = prior / prior.sum()
            for rn, roc in cases:
                nodes = [h for h in nodes_of(T, B) if sum(h) < B]
                pairs = []
                for qs in itertools.product(grid, repeat=len(nodes)):
                    qmap = dict(zip(nodes, qs))
                    for h in nodes_of(T, B):
                        qmap.setdefault(h, 0.0)
                    pairs.append(recursive(T, B, roc, prior, qmap))
                pairs = np.array(pairs)
                V, _, _ = C.exact_dp(roc, T, B, 0, 1)
                caps, jf = j_fine(T, B, roc, prior)
                bf = frontier_from_pairs(pairs, caps)
                fin = np.isfinite(bf) & np.isfinite(jf)
                d2 = np.diff(jf[np.isfinite(jf)], 2)
                key = f'T={T} B={B} prior={pn} roc={rn}'
                out['frontier'][key] = dict(grid_trees=len(pairs), minimax=float(V[0, T, B]), J_fine_at_minimax=float(jf[0]),
                                            min_worst_grid_trees=float(pairs[:, 0].min()),
                                            max_J_fine_minus_gridtrees=float(np.max(jf[fin] - bf[fin])),
                                            mean_gridtrees_minus_J_fine=float(np.mean(bf[fin] - jf[fin])),
                                            J_fine_min_second_difference=float(d2.min()) if len(d2) else None,
                                            J_unconstrained_fine=float(jf[-1]), J_unconstrained_grid=float(bf[-1]))
                print(key, out['frontier'][key], flush=True)
    (Path(__file__).parent/'outputs/forecasts.json').write_text(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
