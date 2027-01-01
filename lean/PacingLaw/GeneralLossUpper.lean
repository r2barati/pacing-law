import PacingLaw.GeneralLoss
/-! # Theorem 6 (ii): the schedule that needs `𝒩(v)` checks, with a reserve against bad luck -/
open Set Finset MeasureTheory ProbabilityTheory

namespace PacingLaw
open Roc

/-- Hoeffding's lemma for a coin -/
lemma coin_mgf {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (t : ℝ) :
    q * Real.exp t + (1 - q) ≤ Real.exp (t * q + t^2 / 8) := by
  have hq' := sub_nonneg.2 hq.2
  let μ : Measure ℝ := ENNReal.ofReal q • Measure.dirac 1 + ENNReal.ofReal (1-q) • Measure.dirac 0
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hq.1 hq']; simp⟩
  have hint : ∀ h : ℝ → ℝ, ∫ x, h x ∂μ = q * h 1 + (1-q) * h 0 := by
    intro h
    have i1 : Integrable h (ENNReal.ofReal q • Measure.dirac (1:ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have i0 : Integrable h (ENNReal.ofReal (1-q) • Measure.dirac (0:ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    simp only [μ]
    rw [integral_add_measure i1 i0, integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac, ENNReal.toReal_ofReal hq.1, ENNReal.toReal_ofReal hq']
    simp
  have hae : ∀ᵐ x ∂μ, id x ∈ Icc (0:ℝ) 1 := by
    simp only [μ, id]
    rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure ((ae_dirac_iff (p := fun x => x ∈ Icc (0:ℝ) 1) measurableSet_Icc).2 (by simp)) _,
      Measure.ae_smul_measure ((ae_dirac_iff (p := fun x => x ∈ Icc (0:ℝ) 1) measurableSet_Icc).2 (by simp)) _⟩
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := id) aemeasurable_id hae).mgf_le t
  simp only [mgf, hint, id] at h
  have hv : ((((‖(1:ℝ) - 0‖₊ / 2) ^ 2 : NNReal)) : ℝ) = 1/4 := by norm_num
  rw [hv] at h
  have e : q * Real.exp t + (1 - q) = Real.exp (t*q) *
      (q * Real.exp (t * (1 - (q * 1 + (1-q) * 0))) + (1-q) * Real.exp (t * (0 - (q * 1 + (1-q) * 0)))) := by
    rw [mul_add, mul_left_comm, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    ring_nf; simp only [Real.exp_zero]; ring
  rw [e, Real.exp_add]
  refine mul_le_mul_of_nonneg_left (h.trans (le_of_eq (by ring_nf))) (Real.exp_pos _).le

/-- check at the rates of the theorem, independently, while budget lasts -/
noncomputable def schedule (R : Roc) (γ : ℝ) (ℓ : ℕ → ℝ) (v : ℝ) : (n b : ℕ) → Policy n
  | 0, _ => .done
  | n+1, 0 => .step 0 0 (schedule R γ ℓ v n 0) (schedule R γ ℓ v n 0)
  | n+1, b+1 => .step (R.g (share γ ℓ v (n+1))) (R.f (R.g (share γ ℓ v (n+1))))
      (schedule R γ ℓ v n b) (schedule R γ ℓ v n (b+1))

section
variable {R : Roc} {γ : ℝ} {ℓ : ℕ → ℝ}

lemma schedule_fits (v : ℝ) : ∀ n b, (schedule R γ ℓ v n b).Fits b
  | 0, _ => trivial
  | n+1, 0 => ⟨rfl, rfl, schedule_fits v n 0⟩
  | n+1, b+1 => ⟨schedule_fits v n b, schedule_fits v n (b+1)⟩

lemma schedule_valid (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hℓ : ∀ n, 0 ≤ ℓ n) (hm : Monotone ℓ) {v : ℝ} {T : ℕ}
    (hv : (1 - γ) * ℓ T ≤ v) : ∀ n b, n ≤ T → (schedule R γ ℓ v n b).Valid R
  | 0, _, _ => trivial
  | n+1, 0, h => by
      have ih := schedule_valid hγ hγ1 hℓ hm hv n 0 (by omega)
      exact ⟨by simp, by simp [R.zero], ih, ih⟩
  | n+1, b+1, h => by
      have hs := (R.g_mem (share_le_one hγ hℓ (floor_mono hγ1 hm h hv))).1
      exact ⟨hs, ⟨R.nonneg hs, le_rfl⟩, schedule_valid hγ hγ1 hℓ hm hv n b (by omega),
        schedule_valid hγ hγ1 hℓ hm hv n (b+1) (by omega)⟩

lemma schedule_loss (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hℓ : ∀ n, 0 ≤ ℓ n) (hm : Monotone ℓ) {v t : ℝ} {T : ℕ}
    (hv : (1 - γ) * ℓ T ≤ v) (ht : 0 ≤ t) : ∀ n b, n ≤ T →
    (schedule R γ ℓ v n b).loss γ ℓ ≤ v + ℓ T * Real.exp (t * (need R γ ℓ n v - b) + n * (t^2/8))
  | 0, b, _ => by
      have : 0 ≤ v := (mul_nonneg (sub_nonneg.2 hγ1) (hℓ T)).trans hv
      simp only [schedule, Policy.loss]
      exact add_nonneg this (mul_nonneg (hℓ T) (Real.exp_pos _).le)
  | n+1, 0, h => by
      have hv0 : 0 ≤ v := (mul_nonneg (sub_nonneg.2 hγ1) (hℓ T)).trans hv
      have hneed : ∀ k ≤ T, 0 ≤ need R γ ℓ k v := fun k hk => sum_nonneg fun i hi =>
        R.g_nonneg (share_le_one hγ hℓ (floor_mono hγ1 hm (by have := Finset.mem_range.1 hi; omega) hv))
      have key : ∀ k ≤ T, (schedule R γ ℓ v k 0).loss γ ℓ ≤ ℓ T := by
        intro k
        induction k with
        | zero => intro _; simpa [schedule, Policy.loss] using hℓ T
        | succ k ih => intro hk; simpa [schedule, Policy.loss] using ⟨hm hk, ih (by omega)⟩
      have he : 1 ≤ Real.exp (t * (need R γ ℓ (n+1) v - (0:ℕ)) + ((n+1 : ℕ):ℝ) * (t^2/8)) := by
        apply Real.one_le_exp
        have := hneed (n+1) h
        simp only [Nat.cast_zero, sub_zero]; positivity
      nlinarith [key (n+1) h, hℓ T]
  | n+1, b+1, h => by
      have hs1 := share_le_one hγ hℓ (floor_mono hγ1 hm h hv)
      have hq := R.g_mem hs1
      set q := R.g (share γ ℓ v (n+1)) with hqd
      have ic := schedule_loss hγ hγ1 hℓ hm hv ht n b (by omega)
      have iw := schedule_loss hγ hγ1 hℓ hm hv ht n (b+1) (by omega)
      have hv0 : 0 ≤ v := (mul_nonneg (sub_nonneg.2 hγ1) (hℓ T)).trans hv
      have hneed : need R γ ℓ (n+1) v = need R γ ℓ n v + q := Finset.sum_range_succ _ _
      simp only [schedule, Policy.loss, ← hqd]
      refine max_le ?_ ?_
      · have : (1 - γ * R.f q) * ℓ (n+1) ≤ v := by
          rcases (hℓ (n+1)).eq_or_lt with h0 | h0
          · simp [← h0, hv0]
          · have h1 : γ * ℓ (n+1) * share γ ℓ v (n+1) ≥ ℓ (n+1) - v := by
              unfold share
              rw [mul_div_cancel₀ _ (mul_pos hγ h0).ne']; exact le_max_right _ _
            nlinarith [mul_le_mul_of_nonneg_left hq.2 (mul_pos hγ h0).le]
        exact this.trans (le_add_of_nonneg_right (mul_nonneg (hℓ T) (Real.exp_pos _).le))
      · set X := t * (need R γ ℓ n v - ((b+1:ℕ):ℝ)) + n * (t^2/8) with hX
        have e1 : t * (need R γ ℓ n v - (b:ℝ)) + n * (t^2/8) = t + X := by rw [hX]; push_cast; ring
        have e2 : t * (need R γ ℓ (n+1) v - ((b+1:ℕ):ℝ)) + ((n+1:ℕ):ℝ) * (t^2/8)
            = (t * q + t^2/8) + X := by rw [hX, hneed]; push_cast; ring
        rw [e1, Real.exp_add] at ic
        rw [e2, Real.exp_add]
        have hc := mul_le_mul_of_nonneg_right (coin_mgf hq.1 t) (mul_nonneg (hℓ T) (Real.exp_pos X).le)
        have h1 := mul_le_mul_of_nonneg_left ic hq.1.1
        have h2 := mul_le_mul_of_nonneg_left iw (sub_nonneg.2 hq.1.2)
        nlinarith

/-- **Theorem 6 (ii).**  With `B ≥ 𝒩(v) + √(½ T ln T)`, a valid strategy that never exceeds `B` checks has
worst-case loss at most `v + ℓ(T)/T`. -/
theorem general_loss_upper (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hℓ : ∀ n, 0 ≤ ℓ n) (hm : Monotone ℓ)
    {T B : ℕ} (hT : 0 < T) {v : ℝ} (hv : (1 - γ) * ℓ T ≤ v)
    (hB : need R γ ℓ T v + √(T * Real.log T / 2) ≤ B) :
    ∃ p : Policy T, p.Valid R ∧ p.Fits B ∧ p.loss γ ℓ ≤ v + ℓ T / T := by
  refine ⟨schedule R γ ℓ v T B, schedule_valid hγ hγ1 hℓ hm hv T B le_rfl, schedule_fits v T B, ?_⟩
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  set s := √(T * Real.log T / 2) with hs
  have hlog : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  have hs2 : s^2 = T * Real.log T / 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine (schedule_loss (t := 4*s/T) hγ hγ1 hℓ hm hv (by positivity) T B le_rfl).trans ?_
  have : 4*s/T * (need R γ ℓ T v - B) + T * ((4*s/T)^2/8) ≤ - Real.log T := by
    have h1 : 4*s/T * (need R γ ℓ T v - B) ≤ 4*s/T * (-s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 4*s/T * (-s) + T * ((4*s/T)^2/8) = - Real.log T := by
      field_simp; nlinarith [hs2]
    linarith
  have h3 := Real.exp_le_exp.2 this
  rw [Real.exp_neg, Real.exp_log hT'] at h3
  have := mul_le_mul_of_nonneg_left h3 (hℓ T)
  rw [div_eq_mul_inv (ℓ T)]; linarith
end
end PacingLaw
