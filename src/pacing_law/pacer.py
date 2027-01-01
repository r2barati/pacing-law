import numpy as np

from .game import NO_DETECTOR, exact_game, roc_from_scores, silent_game


class Pacer:
    """Decides, step by step, when to spend one of B checks over T steps.

    T, B, m : steps, checks, and failures that can be tolerated
    calm_scores, strike_scores : calibration scores of a monitor, higher = more suspicious; leave out both for no monitor
    d : how many steps one check protects, including its own
    noticed : True if you find out about a tolerated failure and will call record_failure(); False if it can go unseen
    confidence : for example 0.9, to make `value` hold with that probability although calibration data are limited.
        Needs noticed=True and d=1. It checks more cautiously, so its typical loss is higher.
    value : worst-case expected loss, in steps
    """

    def __init__(self, T, B, m=0, calm_scores=None, strike_scores=None, d=1, noticed=True, confidence=None, seed=None):
        if (calm_scores is None) != (strike_scores is None):
            raise ValueError("give both calm_scores and strike_scores, or neither")
        self.has_monitor, self.noticed = calm_scores is not None, bool(noticed)
        if confidence is not None and not (self.has_monitor and noticed and d == 1):
            raise ValueError("confidence needs calibration scores, noticed=True and d=1")
        self.roc, self._thr = roc_from_scores(calm_scores, strike_scores, confidence) if self.has_monitor else (NO_DETECTOR, None)
        if noticed:
            V, self._Q = exact_game(T, B, m, self.roc, d)
        else:
            V, Q = silent_game(T, B, m, self.roc, d)
            self._Q = np.broadcast_to(Q, V.shape)       # the same rates whatever the hidden number of failures
        self.value = float(V[m, T, B])
        self.steps_left, self.checks_left, self.failures_left, self.d = int(T), int(B), int(m), int(d)
        self._protected = 0
        self._rng = np.random.default_rng(seed)

    @property
    def rate(self):
        """Probability of checking a calm step now."""
        if self.steps_left == 0 or self.checks_left == 0 or self._protected:
            return 0.0
        return float(self._Q[self.failures_left, self.steps_left, self.checks_left])

    def step(self, score=None):
        """Advance one step and return True if this step should be checked."""
        if self.steps_left == 0:
            raise RuntimeError("all T steps have been used")
        if self.has_monitor and (score is None or not np.isfinite(score)):
            raise ValueError("a finite score is needed at every step")
        q, check = self.rate, False
        if self._protected:
            self._protected -= 1
        elif self.checks_left:
            u = self._rng.random()
            if not self.has_monitor:
                check = u < q
            else:   # mix the two threshold tests on either side of q
                k = int(np.clip(np.searchsorted(self.roc[:, 0], q, side="left"), 1, len(self.roc) - 1))
                q0, q1 = self.roc[k - 1, 0], self.roc[k, 0]
                check = bool(score >= self._thr[k if u < (q - q0) / (q1 - q0) else k - 1])
        if check:
            self.checks_left -= 1
            self._protected = self.d - 1
        self.steps_left -= 1
        return check

    def record_failure(self):
        """Tell the pacer that a tolerated failure has been noticed."""
        if not self.noticed:
            raise RuntimeError("this pacer was made with noticed=False")
        if self.failures_left == 0:
            raise RuntimeError("no tolerated failures are left")
        self.failures_left -= 1
