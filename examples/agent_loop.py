"""Pace 20 reviews over 200 agent actions and compare the worst case with uniform pacing."""
import numpy as np

from pacing_law import Pacer, checks_needed, f_of, roc_from_scores, worst_case_loss

T, B, m = 200, 20, 1
rng = np.random.default_rng(0)
harmless, harmful = rng.normal(0, 1, 2000), rng.normal(1.5, 1, 500)  # past monitor scores

pacer = Pacer(T=T, B=B, m=m, calm_scores=harmless, strike_scores=harmful, seed=0)
reviewed = [t for t, score in enumerate(rng.normal(0, 1, T)) if pacer.step(score)]
print(f"reviewed {len(reviewed)} of {T} actions: {reviewed}")
print(f"worst-case expected loss: {pacer.value:.1f} steps")

roc, _ = roc_from_scores(harmless, harmful)

def uniform(j, n, b):
    """Check at the even pace b/n with the same monitor."""
    q = np.minimum(b / n, 1)
    return q, f_of(roc, q)


print(f"the same for uniform pacing:   {worst_case_loss(uniform, T, B, m):.1f} steps")
print("reviews needed for a loss of at most 10 steps:", checks_needed(T=T, max_loss=10, m=m, roc=roc))
