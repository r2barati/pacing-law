import PacingLaw.Roc
/-! # The pacing game with tolerated failures
`k = m + 1` counts the unchecked strikes that end the game (`k = 0`: the loss is realised), `n` the steps left,
`b` the checks left, and a check protects `e + 1 = d` steps.  `ℓ n` is the loss of a failure with `n` steps left. -/
open Set

namespace PacingLaw

/-- strategies of the defender: a tree over everything it can observe -/
inductive Strat (e : ℕ) : ℕ → ℕ → ℕ → Type
  | lost (n b : ℕ) : Strat e 0 n b
  | done (k b : ℕ) : Strat e (k+1) 0 b
  /-- no budget: only the continuations after a strike and after a wait -/
  | broke {k n : ℕ} (struck : Strat e k n 0) (wait : Strat e (k+1) n 0) : Strat e (k+1) (n+1) 0
  /-- check calm steps with probability `q` and strikes with probability `a` -/
  | step {k n b : ℕ} (q a : ℝ) (struck : Strat e k n (b+1)) (wait : Strat e (k+1) n (b+1))
      (checked : Strat e (k+1) (n-e) b) : Strat e (k+1) (n+1) (b+1)

namespace Strat
variable (R : Roc) (ℓ : ℕ → ℝ) {e : ℕ}

def Valid : ∀ {k n b}, Strat e k n b → Prop
  | _, _, _, lost _ _ => True
  | _, _, _, done _ _ => True
  | _, _, _, broke s w => Valid s ∧ Valid w
  | _, _, _, step q a s w c => q ∈ Icc (0:ℝ) 1 ∧ a ∈ Icc (0:ℝ) (R.f q) ∧ Valid s ∧ Valid w ∧ Valid c

/-- worst-case expected loss against an adversary who sees budget and buffer and chooses to strike or wait -/
noncomputable def loss : ∀ {k n b}, Strat e k n b → ℝ
  | _, _, _, lost n _ => ℓ (n+1)
  | _, _, _, done _ _ => 0
  | _, _, _, broke s w => max (loss s) (loss w)
  | _, _, _, step q a s w c => max ((1-a) * loss s) ((1-q) * loss w + q * loss c)
end Strat

/-- the value, defined by the Bellman recursion (1) of the paper (`V_m = val (m+1)`, `d = e + 1`) -/
noncomputable def val (R : Roc) (e : ℕ) (ℓ : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, n, _ => ℓ (n+1)
  | _+1, 0, _ => 0
  | k+1, n+1, 0 => max (val R e ℓ k n 0) (val R e ℓ (k+1) n 0)
  | k+1, n+1, b+1 => sInf ((fun q => max ((1 - R.f q) * val R e ℓ k n (b+1))
      ((1-q) * val R e ℓ (k+1) n (b+1) + q * val R e ℓ (k+1) (n-e) b)) '' Icc 0 1)
termination_by k n _ => (k, n)
decreasing_by all_goals simp_wf; omega

section
variable {R : Roc} {e : ℕ} {ℓ : ℕ → ℝ}

@[simp] lemma val_zero (n b : ℕ) : val R e ℓ 0 n b = ℓ (n+1) := by rw [val]
@[simp] lemma val_done (k b : ℕ) : val R e ℓ (k+1) 0 b = 0 := by rw [val]
lemma val_broke (k n : ℕ) : val R e ℓ (k+1) (n+1) 0 = max (val R e ℓ k n 0) (val R e ℓ (k+1) n 0) := by
  rw [val]
lemma val_step (k n b : ℕ) : val R e ℓ (k+1) (n+1) (b+1) =
    sInf ((fun q => max ((1 - R.f q) * val R e ℓ k n (b+1))
      ((1-q) * val R e ℓ (k+1) n (b+1) + q * val R e ℓ (k+1) (n-e) b)) '' Icc 0 1) := by rw [val]

lemma val_nonneg (hℓ : ∀ n, 0 ≤ ℓ n) : ∀ k n b, 0 ≤ val R e ℓ k n b
  | 0, n, b => by simpa using hℓ (n+1)
  | k+1, 0, b => by simp
  | k+1, n+1, 0 => by rw [val_broke]; exact le_max_of_le_left (val_nonneg hℓ k n 0)
  | k+1, n+1, b+1 => by
      rw [val_step]
      refine Real.sInf_nonneg ?_
      rintro _ ⟨q, hq, rfl⟩
      exact le_max_of_le_left (mul_nonneg (sub_nonneg.2 (R.le_one q hq)) (val_nonneg hℓ k n (b+1)))

/-- the minimum over check rates is attained -/
lemma val_attained (k n b : ℕ) : ∃ q ∈ Icc (0:ℝ) 1, val R e ℓ (k+1) (n+1) (b+1) =
    max ((1 - R.f q) * val R e ℓ k n (b+1)) ((1-q) * val R e ℓ (k+1) n (b+1) + q * val R e ℓ (k+1) (n-e) b) := by
  have hc : ContinuousOn (fun q => max ((1 - R.f q) * val R e ℓ k n (b+1))
      ((1-q) * val R e ℓ (k+1) n (b+1) + q * val R e ℓ (k+1) (n-e) b)) (Icc 0 1) := by
    have := R.continuousOn
    fun_prop
  obtain ⟨q, hq, h⟩ := isCompact_Icc.exists_sInf_image_eq (nonempty_Icc.2 zero_le_one) hc
  exact ⟨q, hq, by rw [val_step]; exact h⟩

lemma val_step_le (hℓ : ∀ n, 0 ≤ ℓ n) (k n b : ℕ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    val R e ℓ (k+1) (n+1) (b+1) ≤
    max ((1 - R.f q) * val R e ℓ k n (b+1)) ((1-q) * val R e ℓ (k+1) n (b+1) + q * val R e ℓ (k+1) (n-e) b) := by
  rw [val_step]
  refine csInf_le ⟨0, ?_⟩ ⟨q, hq, rfl⟩
  rintro _ ⟨p, hp, rfl⟩
  exact le_max_of_le_left (mul_nonneg (sub_nonneg.2 (R.le_one p hp)) (val_nonneg hℓ k n (b+1)))

/-- no strategy does better than the recursion -/
theorem val_le_loss (hℓ : ∀ n, 0 ≤ ℓ n) : ∀ {k n b} (s : Strat e k n b), s.Valid R →
    val R e ℓ k n b ≤ s.loss ℓ
  | _, _, _, .lost n b, _ => by simp [Strat.loss]
  | _, _, _, .done k b, _ => by simp [Strat.loss]
  | _, _, _, .broke s w, h => by
      rw [val_broke]; exact max_le_max (val_le_loss hℓ s h.1) (val_le_loss hℓ w h.2)
  | k+1, n+1, b+1, .step q a s w c, h => by
      obtain ⟨hq, ha, hs, hw, hc⟩ := h
      refine (val_step_le hℓ _ _ _ hq).trans (max_le_max ?_ ?_)
      · exact mul_le_mul (by linarith [ha.2]) (val_le_loss hℓ s hs) (val_nonneg hℓ _ _ _)
          (by linarith [ha.2, R.le_one q hq])
      · exact add_le_add (mul_le_mul_of_nonneg_left (val_le_loss hℓ w hw) (sub_nonneg.2 hq.2))
          (mul_le_mul_of_nonneg_left (val_le_loss hℓ c hc) hq.1)

/-- and some strategy attains it -/
theorem exists_optimal : ∀ k n b, ∃ s : Strat e k n b, s.Valid R ∧ s.loss ℓ = val R e ℓ k n b
  | 0, n, b => ⟨.lost n b, trivial, by simp [Strat.loss]⟩
  | k+1, 0, b => ⟨.done k b, trivial, by simp [Strat.loss]⟩
  | k+1, n+1, 0 => by
      obtain ⟨s, hs, es⟩ := exists_optimal k n 0
      obtain ⟨w, hw, ew⟩ := exists_optimal (k+1) n 0
      exact ⟨.broke s w, ⟨hs, hw⟩, by rw [val_broke, Strat.loss, es, ew]⟩
  | k+1, n+1, b+1 => by
      obtain ⟨s, hs, es⟩ := exists_optimal k n (b+1)
      obtain ⟨w, hw, ew⟩ := exists_optimal (k+1) n (b+1)
      obtain ⟨c, hc, ec⟩ := exists_optimal (k+1) (n-e) b
      obtain ⟨q, hq, h⟩ := val_attained (R := R) (e := e) (ℓ := ℓ) k n b
      exact ⟨.step q (R.f q) s w c, ⟨hq, ⟨R.nonneg hq, le_rfl⟩, hs, hw, hc⟩, by
        rw [h, Strat.loss, es, ew, ec]⟩
termination_by k n _ => (k, n)
decreasing_by all_goals simp_wf; omega

/-- **Equation (2)** is the minimax value over all strategies. -/
theorem val_isLeast (hℓ : ∀ n, 0 ≤ ℓ n) (k n b : ℕ) :
    IsLeast {x | ∃ s : Strat e k n b, s.Valid R ∧ s.loss ℓ = x} (val R e ℓ k n b) :=
  ⟨exists_optimal k n b, by rintro _ ⟨s, hs, rfl⟩; exact val_le_loss hℓ s hs⟩

/-- without budget the loss is the remaining time minus the tolerated failures -/
lemma val_no_budget : ∀ m n, val R e (fun n => (n:ℝ)) (m+1) n 0 = ((n - m : ℕ) : ℝ)
  | m, 0 => by simp
  | 0, n+1 => by
      rw [val_broke, val_no_budget 0 n]; simp
  | m+1, n+1 => by
      rw [val_broke, val_no_budget m n, val_no_budget (m+1) n]
      rw [Nat.add_sub_add_right]
      exact max_eq_left (by exact_mod_cast (by omega : n - (m+1) ≤ n - m))
end
end PacingLaw
