import PacingLaw
/-! Prints the axioms behind each result.  Expected: only `propext`, `Classical.choice`, `Quot.sound`
(the standard axioms of Lean and Mathlib), and never `sorryAx`. -/
open PacingLaw
#print axioms value_isLeast
#print axioms pacing_law
#print axioms budget_curve
#print axioms value_bounds
#print axioms value_gap
#print axioms value_tendsto
#print axioms sqrt_gap_law
#print axioms no_detector_closed_form
#print axioms constant_loss
#print axioms constant_loss_rate
#print axioms safe_iff
#print axioms safe_nonempty
#print axioms safe_convex
#print axioms follow_safe
#print axioms need_le_calm
#print axioms general_loss_lower
#print axioms general_loss_upper
#print axioms silent_law
#print axioms silent_bounds
#print axioms silent_tendsto
#print axioms silence_costs
#print axioms silence_costs_linear
#print axioms IsLaw.modulus
#print axioms IsLaw.finite_upper
#print axioms radius_closed_form
#print axioms alert_closed_form
#print axioms Rounding.exists_mixture
#print axioms Oblivious.oblivious_bounds
#print axioms Oblivious.adaptive_gt_oblivious
