import Mathlib
/-! # Detectors
A detector is a concave ROC curve `f` on `[0,1]` with a bounded likelihood ratio: checking calm steps with
probability `q` allows checking strikes with probability `f q`.  `g` is the inverse ROC. -/
open Set

namespace PacingLaw

structure Roc where
  f : ℝ → ℝ
  concave : ConcaveOn ℝ (Icc 0 1) f
  zero : f 0 = 0
  one : f 1 = 1
  le_one : ∀ q ∈ Icc (0:ℝ) 1, f q ≤ 1
  κ : ℝ
  κ_pos : 0 < κ
  /-- bounded likelihood ratio -/
  lik : ∀ q ∈ Icc (0:ℝ) 1, κ * f q ≤ q

namespace Roc
variable (R : Roc)

/-- inverse ROC: least false-check rate that catches strikes with probability `y` -/
noncomputable def g (y : ℝ) : ℝ := sInf {q | q ∈ Icc (0:ℝ) 1 ∧ y ≤ R.f q}

lemma self_le {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : q ≤ R.f q := by
  have h := R.concave.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 hq.2) hq.1 (by ring : (1 - q) + q = 1)
  simpa [R.zero, R.one] using h

lemma nonneg {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : 0 ≤ R.f q := hq.1.trans (R.self_le hq)

lemma continuousOn : ContinuousOn R.f (Icc 0 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0
    have hu : Filter.Tendsto (fun q : ℝ => q / R.κ) (nhdsWithin 0 (Icc 0 1)) (nhds 0) := by
      have : Continuous fun q : ℝ => q / R.κ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hl : Filter.Tendsto (fun q : ℝ => q) (nhdsWithin 0 (Icc 0 1)) (nhds 0) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    unfold ContinuousWithinAt
    rw [R.zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq using R.self_le hq
    · filter_upwards [self_mem_nhdsWithin] with q hq
      rw [le_div_iff₀ R.κ_pos]; linarith [R.lik q hq]
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · subst h1
    have hl : Filter.Tendsto (fun q : ℝ => q) (nhdsWithin 1 (Icc 0 1)) (nhds 1) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    unfold ContinuousWithinAt
    rw [R.one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq using R.self_le hq
    · filter_upwards [self_mem_nhdsWithin] with q hq using R.le_one q hq
  · have h : ConcaveOn ℝ (Ioo 0 1) R.f := R.concave.subset Ioo_subset_Icc_self (convex_Ioo 0 1)
    exact ((h.continuousOn isOpen_Ioo).continuousAt (Ioo_mem_nhds h0 h1)).continuousWithinAt

lemma bdd (y : ℝ) : BddBelow {q | q ∈ Icc (0:ℝ) 1 ∧ y ≤ R.f q} := ⟨0, fun _ h => h.1.1⟩

lemma g_mem {y : ℝ} (hy : y ≤ 1) : R.g y ∈ Icc (0:ℝ) 1 ∧ y ≤ R.f (R.g y) := by
  have hc : IsClosed {q | q ∈ Icc (0:ℝ) 1 ∧ y ≤ R.f q} :=
    R.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  exact hc.csInf_mem ⟨1, right_mem_Icc.2 zero_le_one, by rw [R.one]; exact hy⟩ (R.bdd y)

lemma g_le {y q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (h : y ≤ R.f q) : R.g y ≤ q := csInf_le (R.bdd y) ⟨hq, h⟩

lemma g_nonneg {y : ℝ} (hy : y ≤ 1) : 0 ≤ R.g y := (R.g_mem hy).1.1

lemma g_mono {y z : ℝ} (h : y ≤ z) (hz : z ≤ 1) : R.g y ≤ R.g z :=
  R.g_le (R.g_mem hz).1 (h.trans (R.g_mem hz).2)

lemma g_zero : R.g 0 = 0 :=
  le_antisymm (R.g_le (left_mem_Icc.2 zero_le_one) R.zero.ge) (R.g_nonneg zero_le_one)

lemma g_convex : ConvexOn ℝ (Iic 1) R.g := by
  refine ⟨convex_Iic 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' := R.g_mem hx; have hy' := R.g_mem hy
  refine R.g_le ((convex_Icc 0 1) hx'.1 hy'.1 ha hb hab) (le_trans ?_ (R.concave.2 hx'.1 hy'.1 ha hb hab))
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx'.2 ha) (mul_le_mul_of_nonneg_left hy'.2 hb)

/-- `g y ≥ κ y` -/
lemma g_ge {y : ℝ} (hy : y ≤ 1) : R.κ * y ≤ R.g y :=
  (mul_le_mul_of_nonneg_left (R.g_mem hy).2 R.κ_pos.le).trans (R.lik _ (R.g_mem hy).1)

end Roc
end PacingLaw
