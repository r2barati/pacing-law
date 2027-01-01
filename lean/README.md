# Machine-checked proofs

Lean 4 (v4.37.1) with Mathlib. From the repository root:

```bash
bash scripts/check_proofs.sh
```

The script downloads prebuilt Mathlib, checks every proof, and fails if any result uses `sorry` or a non-standard axiom.

## What is checked

`V_m(n,b)` is `val R e ℓ (m+1) n b`, `φ_m` is `φ (m+1)`, and `d = e + 1`. Every result holds for every concave ROC curve with a bounded likelihood ratio, unless it says "no detector".

| Paper | Lean | File |
|---|---|---|
| Equation (1) is the minimax value over all strategy trees on the budget and buffer history | `value_isLeast` | `Game`, `Main` |
| Theorem 1: the law exists, is unique, decreases, is convex; vigilance escalates | `pacing_law`, `Step`, `Step.strictAnti` | `Ode`, `Curve`, `Law`, `Main` |
| Equation (3): the budget curves | `budget_curve` | `Curve`, `Main` |
| Theorem 2, lower bound | `value_bounds` (first part) | `Law` |
| Theorem 2, upper bound `T φ_m(B/T) + C_m T^{3/4}`, `C_m = (m+1)(m+2)√(2d/κ)` (for every `B`, not only `B ≤ T`) | `IsLaw.finite_upper` | `FiniteUpper` |
| Lemma 2, first part: `1 - φ_m(r) ≤ (m+1)√(2dr/κ)` | `IsLaw.modulus` | `FiniteUpper` |
| Theorem 2, √T gap | `sqrt_gap_law` | `ConstantLoss`, `Main` |
| Theorem 3 (i), both forms | `value_bounds` (second part), `value_gap` | `Reserve`, `Main` |
| `V_m(T,B)/T → φ_m(r)` when `B/T → r` | `value_tendsto` | `Main` |
| Corollary 1 (a) | `no_detector_closed_form` | `Main` |
| Corollary 1 (b): binary alert, `0 < α < β < 1`, `d = 1` | `alert_closed_form` | `Corollary` |
| Corollary 1 (c): no detector, radius `d` | `radius_closed_form` | `Corollary` |
| Proposition 1 (ii), constant loss without a detector: value and unique optimal rate `b/n` | `constant_loss`, `constant_loss_rate` | `ConstantLoss` |
| Proposition 5, safe advice (for every `d`) | `safe_iff`, `safe_nonempty`, `safe_convex`, `follow_safe` | `SafeAdvice` |
| Theorem 4: `φ₀(ρ) ≤ W_d(T,B)/T ≤ φ₀((ρ - d/T)₊)` for oblivious hazards, `ρ = Bd/T ≤ 1` | `Oblivious.oblivious_bounds` | `Oblivious`, `Rounding` |
| Theorem 4: `χ_d(ρ) > φ₀(ρ)` for `d ≥ 2`, `ρ ∈ (0,1)`, where `χ_d(ρ) = φ₀^{(d)}(ρ/d)` is the adaptive limit (`value_tendsto`) | `Oblivious.adaptive_gt_oblivious` | `Oblivious`, `Corollary` |
| Theorem 5: `ζ_m` exists, is unique, decreasing and convex | `silent_law` | `SilentLaw`, `SilentMain` |
| Theorem 5: both bounds, with the paper's constants | `silent_bounds` | `SilentLower`, `SilentUpper`, `SilentMain` |
| Theorem 5: `ζ_0 = φ_0`, `ζ_m > φ_m`, and silence costs `Θ(T)` | `silence_costs`, `silence_costs_linear` | `SilentMain` |
| Theorem 6 (i) and (ii) | `need_le_calm`, `general_loss_lower`, `general_loss_upper` | `GeneralLoss`, `GeneralLossUpper` |

## What is not checked

- Theorem 3 (ii), the logarithmic rate. It is proved in the paper. `experiments/verify_log_proof.py` checks the inequalities of that proof numerically.
- Theorem 4: that `χ_d` increases in `d` and tends to `1 - ρ` as `d → ∞`. (Its two bounds, and `χ_d > φ₀` for `d ≥ 2`, are checked.)
- Proposition 1 (i), constant loss with a detector (two finite bounds and their limit). It is proved in the paper and `experiments/verify_constant_loss.py` compares it with exact solutions.
- Proposition 2 (waiting out the formula), Proposition 3 (certificate) and Proposition 4 (forecasts).
- Everything empirical.

## What a reader should still confirm

Lean checks that the proofs are right, not that the definitions say what the paper means. The ones to read are short:

- `Roc` (`Roc.lean`): the detector. `lik` is the bounded likelihood ratio, `κ f(q) ≤ q`.
- `Strat`, `Strat.Valid`, `Strat.loss` (`Game.lean`): the game with tolerated failures. A strategy is a tree over the budget and buffer history. A defender that uses more information, such as past scores or private coins, can be averaged to such a tree by concavity of the ROC; this averaging step is argued in the paper (Lemma 1), not in Lean.
- `Silent.Detector`, `Silent.Policy`, `Silent.loss` (`Silent.lean`): the game of Theorem 5. Scores live in any measurable space; the defender has any measurable memory and is never told of an unchecked strike; `loss` is the best response of an adversary that sees that memory, the clock and its own progress, but not the current score. Private coins of the defender beyond the check itself can be added to the score space. `Detector.attain` says that the ROC curve is attained (Neyman-Pearson); `noScore` shows the setting is not empty.
- `Policy`, `Policy.loss`, `Policy.calm`, `need` (`GeneralLoss.lean`): the game of Theorem 6.
- `Oblivious.Feasible`, `Oblivious.Covered`, `Oblivious.Mixed`, `Mixed.miss`, `Oblivious.W` (`Oblivious.lean`): the game
  of Theorem 4. With no detector the defender learns nothing before the strike, so a defender is a finite mixture
  of check schedules (start times, at most `B`, none inside the `d` steps an earlier check protects); `W` is the
  least `v` such that some mixture holds the loss `(T - t) · P(step t unprotected)` to `v` at every fixed strike
  time `t`. A strike at a random time averages these, so fixed times are the worst case.
- `alert` (`Corollary.lean`): the ROC curve of a binary alert, `f(q) = min((β/α) q, β + (1-β)(q-α)/(1-α))`, the
  concave hull of `(0,0)`, `(α,β)`, `(1,1)`; and `psi`, the paper's `ψ` (`1 - z + z ln z` below `1`, `0` above).
- `Step`, `IsLaw` (`Law.lean`): the law. Uniqueness is proved for the functions `φ_m`.
