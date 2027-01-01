import numpy as np
import pytest

from pacing_law import NO_DETECTOR, Pacer, checks_needed, concave_roc, exact_game, f_of, law, roc_from_scores, silent_game, silent_law, worst_case_loss

ROCS = [NO_DETECTOR, concave_roc([[.1, .6]]), concave_roc([[0, .3], [.2, .8]])]


@pytest.mark.parametrize("roc", ROCS)
@pytest.mark.parametrize("d", [1, 3])
def test_exact_game_matches_brute_force(roc, d):
    T, B, m = 12, 4, 1
    V, Q = exact_game(T, B, m, roc, d)
    q = np.unique(np.concatenate([np.linspace(0, 1, 20001), roc[:, 0]])); f = f_of(roc, q)
    W = np.zeros_like(V)
    for j in range(m + 1):
        for n in range(1, T + 1):
            for b in range(B + 1):
                C = n if j == 0 else W[j-1, n-1, b]
                W[j, n, b] = max(C, W[j, n-1, b]) if b == 0 else np.maximum((1-f)*C, (1-q)*W[j, n-1, b] + q*W[j, max(n-d, 0), b-1]).min()
    assert np.abs(V - W).max() < 2e-2
    assert worst_case_loss(lambda j, n, b: (Q[j, n], f_of(roc, Q[j, n])), T, B, m, d) == pytest.approx(V[m, T, B], abs=1e-9)


@pytest.mark.parametrize("T,d,B,v", [(24, 1, 6, 10.2683), (24, 2, 3, 12.8893), (40, 4, 5, 14.5658), (80, 2, 20, 21.8455)])
def test_values_from_an_independent_implementation(T, d, B, v):
    assert exact_game(T, B, 0, d=d)[0][0, T, B] == pytest.approx(v, abs=1e-4)


def test_law_closed_form_and_lower_bound():
    r, phi = law(2); x = phi[0][1:-1]
    assert np.abs(1 - x + x*np.log(np.maximum(x, 1e-300)) - r[1:-1]).max() < 1e-3
    assert np.interp(.5, r, phi[0]) == pytest.approx(0.186682, abs=1e-4)
    T, V = 200, exact_game(200, 60, 2)[0]
    for m in range(3):
        for B in (5, 20, 60):
            assert V[m, T, B] >= (T-m)*np.interp(B/(T-m), r, phi[m]) - 1e-2


def test_silence_costs_only_with_a_buffer():
    r, phi = law(1); z0, z1 = silent_law(0), silent_law(1); at = np.linspace(.05, .8, 16)
    assert np.abs(np.interp(at, *z0) - np.interp(at, r, phi[0])).max() < 1e-3
    assert (np.interp(at, *z1) > np.interp(at, r, phi[1]) + 1e-4).all()


@pytest.mark.parametrize("d", [1, 3])
def test_pacer_rates_and_budget(d):
    rng = np.random.default_rng(1); calm, bad = np.round(rng.normal(0, 1, 400), 1), np.round(rng.normal(1.5, 1, 150), 1)   # with ties
    p = Pacer(40, 6, 1, calm, bad, d=d, seed=2); state = (p.steps_left, p.checks_left, p._protected); q = p.rate
    def freq(scores):
        hits = 0
        for s in scores:
            p.steps_left, p.checks_left, p._protected = state; hits += p.step(s)
        return hits/len(scores)
    N = 40000
    assert 0 < q < 1
    assert freq(rng.choice(calm, N)) == pytest.approx(q, abs=.01)
    assert freq(rng.choice(bad, N)) == pytest.approx(f_of(p.roc, q), abs=.012)
    for seed in range(30):
        p = Pacer(40, 6, 1, calm, bad, d=d, seed=seed); checks = [p.step(s) for s in rng.choice(calm, 40)]
        at = np.flatnonzero(checks)
        assert sum(checks) == 6 - p.checks_left <= 6 and p.steps_left == 0 and (np.diff(at) >= d).all()


def test_pacer_loss_by_simulation():
    T, B = 15, 4; V, Q = exact_game(T, B, 1); rng = np.random.default_rng(0); worst = 0
    for t0 in (0, 3, 6):                       # strike at t0 and again at the next step
        loss = []
        for seed in range(4000):
            p = Pacer.__new__(Pacer); p.__dict__.update(has_monitor=False, noticed=True, _Q=Q, steps_left=T, checks_left=B, failures_left=1, d=1, _protected=0, _rng=rng)
            out = 0
            for t in range(T):
                n, c = p.steps_left, p.step()
                if t >= t0:
                    if c: break
                    if p.failures_left == 0: out = n; break
                    p.record_failure()
            loss.append(out)
        worst = max(worst, np.mean(loss) - 4*np.std(loss)/np.sqrt(len(loss)))
    assert worst <= V[1, T, B]


def test_edges_and_errors():
    p = Pacer(5, 0); assert p.value == 5 and not any(p.step() for _ in range(5))
    with pytest.raises(RuntimeError): p.step()
    with pytest.raises(RuntimeError): p.record_failure()
    assert all(Pacer(5, 5).step() for _ in range(3)) and Pacer(5, 5).value == 0
    for bad in (lambda: Pacer(5, 1, calm_scores=[1.]), lambda: Pacer(0, 1), lambda: Pacer(5, -1), lambda: Pacer(5, 1, 0, [np.nan], [1.]),
                lambda: Pacer(5, 1, 0, [0.], [1.]).step(), lambda: concave_roc([[2, 1]])):
        with pytest.raises(ValueError): bad()
    roc, thr = roc_from_scores([0, 1], [2, 3]); assert np.allclose(roc, [[0, 0], [1/3, 1], [1, 1]]) and thr[:2].tolist() == [np.inf, 2]   # perfect monitor, two calm scores


@pytest.mark.parametrize("roc", ROCS)
@pytest.mark.parametrize("d", [1, 2])
def test_silent_game(roc, d):
    T, B, m = 40, 10, 2; W, Q = silent_game(T, B, m, roc, d); V = exact_game(T, B, m, roc, d)[0]
    assert worst_case_loss(lambda j, n, b: (Q[n, b], f_of(roc, Q[n, b])), T, B, m, d) == pytest.approx(W[m, T, B], abs=1e-9)
    assert (W[:, :, 1:] >= V[:, :, 1:] - 1e-9).all()                             # not knowing never helps
    assert np.abs(silent_game(T, B, 0, roc, d)[0] - V[:1]).max() < 1e-9          # without a buffer there is nothing to notice
    p = Pacer(T, B, m, d=d, noticed=False); assert p.value == pytest.approx(silent_game(T, B, m, d=d)[0][m, T, B])
    with pytest.raises(RuntimeError): p.record_failure()


@pytest.mark.parametrize("noticed", [True, False])
def test_checks_needed(noticed):
    T, m, roc = 60, 1, ROCS[1]; game = exact_game if noticed else silent_game
    for x in (0, 3, 20, 60):
        B = checks_needed(T, x, m, roc, noticed=noticed); v = game(T, T, m, roc)[0][m, T]
        assert v[B] <= x + 1e-9 and (B == 0 or v[B-1] > x)
    with pytest.raises(ValueError): checks_needed(5, -1)


def test_confidence_covers_the_true_loss():
    """True score laws are known here: calm uniform, strike with CDF x^3. The certified value must cover the true worst case."""
    rng = np.random.default_rng(0); T, B, m, N = 40, 5, 1, 60; cover = plain = 0
    for _ in range(N):
        calm, bad = rng.random(300), rng.random(100)**(1/3)
        for conf in (.9, None):
            roc, thr = roc_from_scores(calm, bad, conf); V, Q = exact_game(T, B, m, roc); t = np.clip(thr, 0, 1); knots = roc[:, 0]
            true = worst_case_loss(lambda j, n, b: (np.interp(Q[j, n], knots, 1 - t), np.interp(Q[j, n], knots, 1 - t**3)), T, B, m)
            ok = true <= V[m, T, B] + 1e-9
            if conf: cover += ok
            else: plain += ok
    assert cover >= .9*N and plain < .5*N                                        # and without it the promise usually fails
    with pytest.raises(ValueError): Pacer(5, 1, confidence=.9)
    with pytest.raises(ValueError): Pacer(5, 1, 0, [0., 1.], [1., 2.], confidence=1.5)


def test_planned_threshold_is_the_one_that_runs():
    """Many strikes score above every calm score. The rate the plan assumes at each knot must be what its threshold delivers."""
    rng = np.random.default_rng(3); calm, bad = rng.normal(0, 1, 50), rng.normal(4, 1, 80); roc, thr = roc_from_scores(calm, bad)
    assert roc[0].tolist() == [0, 0] and thr[0] == np.inf
    assert np.allclose(roc[1:, 1], [(bad >= t).mean() for t in thr[1:]]) and np.allclose(roc[1:-1, 0], [((calm >= t).sum() + 1)/51 for t in thr[1:-1]])
    p = Pacer(30, 6, 1, calm, bad, seed=0); assert p.rate >= roc[1, 0] and p.step(calm.max() + 5)     # an alarm above all calm scores is checked


@pytest.mark.parametrize("noticed", [True, False])
@pytest.mark.parametrize("calm, bad", [([1.], [1.]), ([0., 1.], [0., 1.]), ([2., 2., 3.], [2., 5.])])
def test_certain_check_also_catches_scores_never_seen(noticed, calm, bad):
    """A check rate of 1 means 'check whatever the score', even below every calibration score."""
    for conf in (None, .9):
        roc, thr = roc_from_scores(calm, bad, conf); assert roc[-1].tolist() == [1, 1] and thr[-1] == -np.inf and thr[0] == np.inf
    p = Pacer(3, 3, calm_scores=calm, strike_scores=bad, noticed=noticed)
    assert p.value == 0 and p.rate == 1 and [p.step(-1e9) for _ in range(3)] == [True]*3 and p.checks_left == 0


def test_constant_loss_with_a_monitor_is_not_uniform():
    """Three steps, one review, loss 1 at the last failure, ROC through (.1, .8): the best rate is 9/97 with no failure left to
    tolerate and 2/27 with one, not 1/3. Uniform pacing is optimal for a constant loss only without a monitor."""
    def rate(roc):
        q = np.linspace(0, 1, 97*27*10+1); f = np.interp(q, *np.array(roc).T); V = {(j, 0, b): 0. for j in (0, 1) for b in (0, 1)}; R = {}
        for n in (1, 2, 3):
            for j in (0, 1):
                V[j, n, 0] = float(n > j); J = np.maximum((1-f)*(V[j-1, n-1, 1] if j else 1), (1-q)*V[j, n-1, 1]+q*V[j, n-1, 0]); R[j, n] = q[J.argmin()]; V[j, n, 1] = J.min()
        return R[0, 3], R[1, 3]
    assert np.allclose(rate([[0, 0], [.1, .8], [1, 1]]), (9/97, 2/27), atol=1e-4) and np.allclose(rate([[0, 0], [1, 1]]), 1/3, atol=1e-4)
