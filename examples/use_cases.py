"""Six questions the package can answer. The monitor scores are simulated; replace them with your own."""
import numpy as np

from pacing_law import Pacer, checks_needed, exact_game, f_of, roc_from_scores, worst_case_loss

T, B, m = 200, 20, 1  # steps, checks, failures that can be tolerated
rng = np.random.default_rng(0)
harmless, harmful = rng.normal(0, 1, 2000), rng.normal(1.5, 1, 500)  # past monitor scores
roc, _ = roc_from_scores(harmless, harmful)

print("1. How many reviews do I need to keep the worst-case loss low?")
for max_loss in (40, 20, 10):
    print(f"   at most {max_loss} steps: {checks_needed(T, max_loss, m, roc)} with the monitor, {checks_needed(T, max_loss, m)} without")

print("2. What if nobody notices a successful attack?")
for noticed in (True, False):
    loss = Pacer(T, B, m, harmless, harmful, noticed=noticed).value
    print(f"   failures {'noticed' if noticed else 'unseen'}: worst-case loss {loss:.1f} steps")

print("3. Which monitor is worth having?")
for name, shift in (("weak", 0.5), ("medium", 1.5), ("strong", 2.5)):
    curve, _ = roc_from_scores(rng.normal(0, 1, 2000), rng.normal(shift, 1, 2000))
    print(f"   {name}: {checks_needed(T, 10, m, curve)} reviews for a loss of at most 10 steps")

print("4. How good is the rule I use today? Here: review every alert until the budget is gone.")
for false_alarms in (0.05, 0.10, 0.20):
    def every_alert(j, n, b):
        return false_alarms, f_of(roc, false_alarms)
    print(f"   {false_alarms:.0%} false alarms: worst-case loss {worst_case_loss(every_alert, T, B, m):.1f} steps")

print("5. What if one check also protects the steps after it?")
for d in (1, 2, 5):
    V, _ = exact_game(T, B, m, roc, d)
    print(f"   {d} step(s) per check: worst-case loss {V[m, T, B]:.1f} steps")

print("6. When should I make 8 surprise visits in 52 weeks, without any monitor?")
visits = Pacer(T=52, B=8, seed=1)
value = visits.value
print(f"   weeks {[week for week in range(1, 53) if visits.step()]}, worst-case loss {value:.1f} weeks")
