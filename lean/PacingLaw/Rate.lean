import PacingLaw.Roc
/-! # The burn rate `G(y) = g(y)/(1 + (d-1) g(y))`, with `e = d - 1` -/
open Set Filter Topology

namespace PacingLaw
namespace Roc
variable (R : Roc) (e : ℕ)

noncomputable def G (y : ℝ) : ℝ := R.g y / (1 + e * R.g y)

/-- `r̄ = G(1)`: the budget per step that makes the loss vanish -/
noncomputable def rbar : ℝ := R.G e 1

variable {R e}

lemma den_pos {y : ℝ} (hy : y ≤ 1) : 0 < 1 + e * R.g y := by have := R.g_nonneg hy; positivity

lemma G_nonneg {y : ℝ} (hy : y ≤ 1) : 0 ≤ R.G e y := div_nonneg (R.g_nonneg hy) (den_pos hy).le

lemma G_zero : R.G e 0 = 0 := by simp [G, R.g_zero]

lemma G_sub {y z : ℝ} (hy : y ≤ 1) (hz : z ≤ 1) :
    R.G e z - R.G e y = (R.g z - R.g y) / ((1 + e * R.g z) * (1 + e * R.g y)) := by
  unfold G; rw [div_sub_div _ _ (den_pos hz).ne' (den_pos hy).ne']; ring

lemma G_mono {y z : ℝ} (h : y ≤ z) (hz : z ≤ 1) : R.G e y ≤ R.G e z := by
  rw [← sub_nonneg, G_sub (h.trans hz) hz]
  exact div_nonneg (sub_nonneg.2 (R.g_mono h hz)) (mul_pos (den_pos hz) (den_pos (h.trans hz))).le

lemma G_le_rbar {y : ℝ} (hy : y ≤ 1) : R.G e y ≤ R.rbar e := G_mono hy le_rfl

/-- `g` grows at least at rate `κ` -/
lemma g_slope {y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) (hz : z ≤ 1) : R.κ * (z - y) ≤ R.g z - R.g y := by
  rcases (hy.trans h).eq_or_lt with h0 | h0
  · have : y = 0 := by linarith
    simp [← h0, this]
  have hc := R.g_convex.2 (show (0:ℝ) ∈ Iic 1 by simp) hz
    (sub_nonneg.2 ((div_le_one h0).2 h)) (div_nonneg hy h0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, R.g_zero, div_mul_cancel₀ _ h0.ne'] at hc
  have h1 := mul_le_mul_of_nonneg_left (R.g_ge hz) (sub_nonneg.2 ((div_le_one h0).2 h))
  have h2 : (1 - y/z) * (R.κ * z) = R.κ * (z - y) := by field_simp
  linarith

lemma G_slope {y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) (hz : z ≤ 1) :
    R.κ / (1+e)^2 * (z - y) ≤ R.G e z - R.G e y := by
  rw [G_sub (h.trans hz) hz, div_mul_eq_mul_div]
  have b : ∀ {x : ℝ}, x ≤ 1 → 1 + e * R.g x ≤ 1 + e := fun hx => by
    have := (R.g_mem hx).1.2; have : (0:ℝ) ≤ e := by positivity
    nlinarith
  refine div_le_div₀ (sub_nonneg.2 (R.g_mono h hz)) (g_slope hy h hz)
    (mul_pos (den_pos hz) (den_pos (h.trans hz))) ?_
  rw [sq]; exact mul_le_mul (b hz) (b (h.trans hz)) (den_pos (h.trans hz)).le (by positivity)

lemma G_strict {y z : ℝ} (hy : 0 ≤ y) (h : y < z) (hz : z ≤ 1) : R.G e y < R.G e z := by
  have := G_slope (R := R) (e := e) hy h.le hz
  have : 0 < R.κ / (1+e)^2 * (z - y) := by have := R.κ_pos; have := sub_pos.2 h; positivity
  linarith

lemma rbar_pos : 0 < R.rbar e := by
  have := G_strict (R := R) (e := e) le_rfl zero_lt_one le_rfl; rwa [G_zero] at this

lemma rbar_le : (1 + e) * R.rbar e ≤ 1 := by
  unfold rbar G
  rw [mul_div_assoc', div_le_one (den_pos le_rfl)]
  have := (R.g_mem le_rfl).1.2; nlinarith

lemma rbar_le_one : R.rbar e ≤ 1 := by
  have := rbar_le (R := R) (e := e); have := rbar_pos (R := R) (e := e)
  have : (0:ℝ) ≤ e := by positivity
  nlinarith

lemma g_continuousOn : ContinuousOn R.g (Iic 1) := by
  intro y hy
  rcases (show y ≤ 1 from hy).eq_or_lt with h1 | h1
  · subst h1
    -- left-continuity at 1, from continuity of the ROC curve
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set q := max 0 (R.g 1 - ε/2) with hq
    have h1m := R.g_mem le_rfl
    have hq01 : q ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [h1m.1.2])⟩
    by_cases h0 : R.g 1 - ε/2 < 0
    · refine ⟨1, one_pos, fun {x} hx _ => ?_⟩
      have := R.g_nonneg hx; have := R.g_mono hx le_rfl
      rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
    · push Not at h0
      have hqe : q = R.g 1 - ε/2 := max_eq_right h0
      have hfq : R.f q < 1 := by
        by_contra hc; push Not at hc
        have := R.g_le hq01 hc; linarith
      refine ⟨1 - R.f q, by linarith, fun {x} hx hd => ?_⟩
      have hx' : x ≤ 1 := hx
      rw [Real.dist_eq, abs_sub_lt_iff] at hd
      have hfx : R.f q < x := by linarith
      have hm := R.g_mem hx'
      have : q < R.g x := by
        by_contra hc; push Not at hc
        -- `f` is non-decreasing
        have hmono : R.f (R.g x) ≤ R.f q := by
          rcases hq01.2.eq_or_lt with h | h
          · rw [h, R.one]; exact R.le_one _ hm.1
          · have hd1 : (0:ℝ) < 1 - R.g x := by linarith
            have hc2 := R.concave.2 hm.1 (right_mem_Icc.2 zero_le_one)
              (div_nonneg (by linarith : 0 ≤ 1 - q) hd1.le) (div_nonneg (by linarith : 0 ≤ q - R.g x) hd1.le)
              (by field_simp; ring)
            simp only [smul_eq_mul, mul_one, R.one] at hc2
            have e1 : (1-q)/(1 - R.g x) * R.g x + (q - R.g x)/(1 - R.g x) = q := by field_simp; ring
            rw [e1] at hc2
            have h3 := R.le_one _ hm.1
            have h4 : 0 ≤ (q - R.g x)/(1 - R.g x) := div_nonneg (by linarith) hd1.le
            have h5 : (1-q)/(1 - R.g x) = 1 - (q - R.g x)/(1 - R.g x) := by field_simp; ring
            rw [h5] at hc2; nlinarith
        linarith [hm.2]
      have := R.g_mono hx' le_rfl
      rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
  · have h : ConvexOn ℝ (Iio 1) R.g := R.g_convex.subset Iio_subset_Iic_self (convex_Iio 1)
    exact ((h.continuousOn isOpen_Iio).continuousAt (Iio_mem_nhds h1)).continuousWithinAt

lemma G_continuousOn : ContinuousOn (R.G e) (Iic 1) :=
  g_continuousOn.div (continuousOn_const.add (continuousOn_const.mul g_continuousOn))
    fun _ hy => (den_pos hy).ne'

/-- inverting `G`: a rate `q` burns at least `a = G(y)` per unit of time iff `q ≥ g(y)` -/
lemma G_inv {y q : ℝ} (hy : y ≤ 1) (h : R.g y ≤ q) : R.G e y ≤ q * (1 - e * R.G e y) := by
  have hd := den_pos (R := R) (e := e) hy
  have : 1 - e * R.G e y = 1 / (1 + e * R.g y) := by unfold G; field_simp; ring
  rw [this, mul_one_div]; exact div_le_div_of_nonneg_right h hd.le
end Roc
end PacingLaw
