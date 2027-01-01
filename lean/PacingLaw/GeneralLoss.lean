import PacingLaw.Roc
/-! # Theorem 6: general losses and audits that miss (`m = 0`, `d = 1`) -/
open Set Finset

namespace PacingLaw
open Roc

/-- A defender strategy for `n` remaining steps, as a tree.  At each step it checks a calm step with
probability `q` and a strike with probability `a`; the continuation may depend on whether a check was made. -/
inductive Policy : ℕ → Type
  | done : Policy 0
  | step {n : ℕ} (q a : ℝ) (checked unchecked : Policy n) : Policy (n+1)

namespace Policy
variable (R : Roc) (γ : ℝ) (ℓ : ℕ → ℝ)

/-- the check rates respect the detector's ROC curve -/
def Valid : ∀ {n}, Policy n → Prop
  | _, done => True
  | _, step q a c w => q ∈ Icc (0:ℝ) 1 ∧ a ∈ Icc (0:ℝ) (R.f q) ∧ Valid c ∧ Valid w

/-- the strategy never uses more than `b` checks -/
def Fits : ∀ {n}, Policy n → ℕ → Prop
  | _, done, _ => True
  | _, step q a _ w, 0 => q = 0 ∧ a = 0 ∧ Fits w 0
  | _, step _ _ c w, b+1 => Fits c b ∧ Fits w (b+1)

/-- Worst-case expected loss: the adversary sees every past check and, at each step, strikes (a checked
strike is caught with probability `γ`, otherwise the loss is `ℓ n`) or waits. -/
noncomputable def loss : ∀ {n}, Policy n → ℝ
  | _, done => 0
  | n+1, step q a c w => max ((1 - γ * a) * ℓ (n+1)) (q * loss c + (1-q) * loss w)

/-- expected number of checks if no strike ever comes -/
def calm : ∀ {n}, Policy n → ℝ
  | _, done => 0
  | _, step q _ c w => q * (1 + calm c) + (1-q) * calm w

lemma calm_le_of_fits : ∀ {n} (p : Policy n) (b : ℕ), p.Valid R → p.Fits b → p.calm ≤ b
  | _, done, b, _, _ => by simp [calm]
  | _, step q a c w, 0, hv, hf => by
      have := calm_le_of_fits w 0 hv.2.2.2 hf.2.2
      simp only [calm, hf.1]; simpa using this
  | _, step q a c w, b+1, hv, hf => by
      have h1 := calm_le_of_fits c b hv.2.2.1 hf.1
      have h2 := calm_le_of_fits w (b+1) hv.2.2.2 hf.2
      have hq := hv.1
      simp only [calm]; push_cast at *
      nlinarith [mul_le_mul_of_nonneg_left h1 hq.1, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hq.2)]
end Policy

/-- share of strikes with `n` steps left that must be checked to keep the loss at `v`: `(1 - v/ℓ)₊/γ` -/
noncomputable def share (γ : ℝ) (ℓ : ℕ → ℝ) (v : ℝ) (n : ℕ) : ℝ := max 0 (ℓ n - v) / (γ * ℓ n)

/-- the budget needed for loss `v`: `𝒩(v) = ∑_{n ≤ T} g((1 - v/ℓ(n))₊/γ)` -/
noncomputable def need (R : Roc) (γ : ℝ) (ℓ : ℕ → ℝ) (T : ℕ) (v : ℝ) : ℝ :=
  ∑ i ∈ range T, R.g (share γ ℓ v (i+1))

section
variable {R : Roc} {γ : ℝ} {ℓ : ℕ → ℝ}

lemma share_nonneg (hγ : 0 < γ) (hℓ : ∀ n, 0 ≤ ℓ n) (v : ℝ) (n : ℕ) : 0 ≤ share γ ℓ v n :=
  div_nonneg (le_max_left _ _) (mul_nonneg hγ.le (hℓ n))

lemma share_le {v a : ℝ} {n : ℕ} (hγ : 0 < γ) (hℓ : ∀ n, 0 ≤ ℓ n) (ha : 0 ≤ a)
    (h : (1 - γ * a) * ℓ n ≤ v) : share γ ℓ v n ≤ a := by
  unfold share
  rcases (hℓ n).eq_or_lt with h0 | h0
  · simp [← h0, ha]
  · rw [div_le_iff₀ (mul_pos hγ h0)]
    exact max_le (by positivity) (by nlinarith)

lemma share_le_one {v : ℝ} {n : ℕ} (hγ : 0 < γ) (hℓ : ∀ n, 0 ≤ ℓ n)
    (h : (1 - γ) * ℓ n ≤ v) : share γ ℓ v n ≤ 1 := share_le hγ hℓ zero_le_one (by simpa using h)

lemma share_anti (hγ : 0 < γ) (hℓ : ∀ n, 0 ≤ ℓ n) {v w : ℝ} (h : v ≤ w) (n : ℕ) :
    share γ ℓ w n ≤ share γ ℓ v n :=
  div_le_div_of_nonneg_right (max_le_max le_rfl (by linarith)) (mul_nonneg hγ.le (hℓ n))

lemma share_convex (hγ : 0 < γ) (hℓ : ∀ n, 0 ≤ ℓ n) (n : ℕ) {v w p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    share γ ℓ (p * v + (1-p) * w) n ≤ p * share γ ℓ v n + (1-p) * share γ ℓ w n := by
  unfold share
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg hγ.le (hℓ n))
  have h1 := le_max_left 0 (ℓ n - v); have h2 := le_max_right 0 (ℓ n - v)
  have h3 := le_max_left 0 (ℓ n - w); have h4 := le_max_right 0 (ℓ n - w)
  have hp' := sub_nonneg.2 hp.2
  refine max_le (add_nonneg (mul_nonneg hp.1 h1) (mul_nonneg hp' h3)) ?_
  nlinarith [mul_le_mul_of_nonneg_left h2 hp.1, mul_le_mul_of_nonneg_left h4 hp']

lemma floor_mono (hγ1 : γ ≤ 1) (hm : Monotone ℓ) {n k : ℕ} (h : k ≤ n) {v : ℝ}
    (hv : (1 - γ) * ℓ n ≤ v) : (1 - γ) * ℓ k ≤ v :=
  (mul_le_mul_of_nonneg_left (hm h) (sub_nonneg.2 hγ1)).trans hv

lemma need_anti (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hℓ : ∀ n, 0 ≤ ℓ n) (hm : Monotone ℓ) {T : ℕ} {v w : ℝ}
    (hv : (1 - γ) * ℓ T ≤ v) (h : v ≤ w) : need R γ ℓ T w ≤ need R γ ℓ T v :=
  sum_le_sum fun i hi => R.g_mono (share_anti hγ hℓ h _)
    (share_le_one hγ hℓ (floor_mono hγ1 hm (by simpa using hi) hv))

lemma need_convex (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hℓ : ∀ n, 0 ≤ ℓ n) (hm : Monotone ℓ) {T : ℕ} {v w p : ℝ}
    (hv : (1 - γ) * ℓ T ≤ v) (hw : (1 - γ) * ℓ T ≤ w) (hp : p ∈ Icc (0:ℝ) 1) :
    need R γ ℓ T (p * v + (1-p) * w) ≤ p * need R γ ℓ T v + (1-p) * need R γ ℓ T w := by
  unfold need
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' : i + 1 ≤ T := by simpa using hi
  have h1 := share_le_one hγ hℓ (floor_mono hγ1 hm hi' hv)
  have h2 := share_le_one hγ hℓ (floor_mono hγ1 hm hi' hw)
  have hp' := sub_nonneg.2 hp.2
  refine (R.g_mono (share_convex hγ hℓ _ hp) (by nlinarith [hp.1])).trans ?_
  simpa using R.g_convex.2 h1 h2 hp.1 hp' (by ring)

/-- the induction behind the lower bound -/
lemma need_le_calm (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hℓ : ∀ n, 0 ≤ ℓ n) (hm : Monotone ℓ) :
    ∀ {n} (p : Policy n), p.Valid R →
      ((1 - γ) * ℓ n ≤ p.loss γ ℓ ∨ n = 0) ∧ need R γ ℓ n (p.loss γ ℓ) ≤ p.calm
  | _, .done, _ => by simp [need, Policy.calm]
  | n+1, .step q a c w, ⟨hq, ha, hc, hw⟩ => by
      obtain ⟨fc, ic⟩ := need_le_calm hγ hγ1 hℓ hm c hc
      obtain ⟨fw, iw⟩ := need_le_calm hγ hγ1 hℓ hm w hw
      set W := (Policy.step q a c w).loss γ ℓ with hW
      have hW1 : (1 - γ * a) * ℓ (n+1) ≤ W := le_max_left _ _
      have hW2 : q * c.loss γ ℓ + (1-q) * w.loss γ ℓ ≤ W := le_max_right _ _
      have ha1 : a ≤ 1 := ha.2.trans (R.le_one q hq)
      have hfl : (1 - γ) * ℓ (n+1) ≤ W :=
        (mul_le_mul_of_nonneg_right (by nlinarith) (hℓ _)).trans hW1
      refine ⟨Or.inl hfl, ?_⟩
      have hstep : R.g (share γ ℓ W (n+1)) ≤ q := R.g_le hq ((share_le hγ hℓ ha.1 hW1).trans ha.2)
      have hrest : need R γ ℓ n W ≤ q * c.calm + (1-q) * w.calm := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; cases c; cases w; simp [need, Policy.calm]
        · have fc' := fc.resolve_right h0.ne'
          have fw' := fw.resolve_right h0.ne'
          have hq' := sub_nonneg.2 hq.2
          have hav : (1 - γ) * ℓ n ≤ q * c.loss γ ℓ + (1-q) * w.loss γ ℓ := by nlinarith [hq.1]
          refine (need_anti hγ hγ1 hℓ hm hav hW2).trans ((need_convex hγ hγ1 hℓ hm fc' fw' hq).trans ?_)
          exact add_le_add (mul_le_mul_of_nonneg_left ic hq.1) (mul_le_mul_of_nonneg_left iw hq')
      have : need R γ ℓ (n+1) W = need R γ ℓ n W + R.g (share γ ℓ W (n+1)) := sum_range_succ _ _
      rw [this]; simp only [Policy.calm]; linarith

/-- **Theorem 6 (i).**  Every strategy with a hard budget of `B` checks that guarantees loss at most `v`
has `v ≥ (1-γ)ℓ(T)` and `B ≥ 𝒩(v)`. -/
theorem general_loss_lower (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hℓ : ∀ n, 0 ≤ ℓ n) (hm : Monotone ℓ)
    {T B : ℕ} (hT : 0 < T) (p : Policy T) (hp : p.Valid R) (hB : p.Fits B) {v : ℝ}
    (hv : p.loss γ ℓ ≤ v) : (1 - γ) * ℓ T ≤ v ∧ need R γ ℓ T v ≤ B := by
  obtain ⟨h1, h2⟩ := need_le_calm hγ hγ1 hℓ hm p hp
  have h1 := h1.resolve_right hT.ne'
  exact ⟨h1.trans hv, (need_anti hγ hγ1 hℓ hm h1 hv).trans (h2.trans (p.calm_le_of_fits R B hp hB))⟩
end
end PacingLaw
