import PacingLaw.Reserve
import PacingLaw.ConstantLoss
import PacingLaw.SafeAdvice
/-! # Main results in one place
`V m n b` is the least worst-case loss over all strategies (`value_isLeast`), `φ (m+1)` is the paper's `φ_m`,
and a check protects `d = e + 1` steps. -/
open Set Filter Topology

namespace PacingLaw
open Roc

/-- value of the game with buffer `m`, `n` steps, `b` checks and loss equal to the remaining time -/
noncomputable abbrev V (R : Roc) (e m n b : ℕ) : ℝ := val R e (fun n => (n:ℝ)) (m+1) n b

theorem value_isLeast (R : Roc) (e m n b : ℕ) :
    IsLeast {x | ∃ s : Strat e (m+1) n b, s.Valid R ∧ s.loss (fun n => (n:ℝ)) = x} (V R e m n b) :=
  val_isLeast (fun n => by positivity) _ _ _

/-- **Theorem 1**: there is a law, it is the only one, it is convex, and vigilance escalates -/
theorem pacing_law (R : Roc) (e : ℕ) : ∃ φ, IsLaw R e φ ∧
    (∀ φ', IsLaw R e φ' → ∀ k r, 0 ≤ r → φ' k r = φ k r) ∧
    (∀ m, ConvexOn ℝ (Ici 0) (φ (m+1))) ∧
    (∀ m, ∀ r ∈ Ioo 0 (R.rbar e), IsLaw.P φ m r < IsLaw.P φ (m+1) r) ∧
    (∀ m, StrictAntiOn (IsLaw.P φ m) (Ioo 0 (R.rbar e))) := by
  obtain ⟨φ, h⟩ := exists_law R e
  refine ⟨φ, h, fun φ' h' k => ?_, h.convex, fun m r hr => h.escalation m hr, h.P_strictAnti⟩
  induction k with
  | zero => intro r _; rw [h.base, h'.base]
  | succ k ih =>
    -- `φ' (k+1)` is also one step above `φ k`
    have S := h'.step k
    have S' : Step R e (φ k) (φ' (k+1)) := by
      refine ⟨S.zero, S.cont, S.anti, S.pos, S.vanish, fun r hr => ih r hr ▸ S.le r hr, ?_, ?_⟩
      · intro r hr; have := S.burn r hr; rwa [ih r hr.1.le] at this
      · intro r hr; have := S.ode r hr; rwa [ih r hr.1.le] at this
    exact step_unique (h.good k) S' (h.step k)

/-- **Equation (3)**: every budget curve of the law -/
theorem budget_curve {R : Roc} {e : ℕ} {φ : ℕ → ℝ → ℝ} (h : IsLaw R e φ) (m : ℕ) {v : ℝ} (hv : 0 < v) :
    ∃ b : ℝ → ℝ, b v = 0 ∧ ContinuousOn b (Ici v) ∧
      (∀ n, v < n → HasDerivAt b (R.G e (max 0 (1 - v / (n * φ m (b n / n))))) n) ∧
      ∀ n, v ≤ n → 0 ≤ b n ∧ n * φ (m+1) (b n / n) = v := by
  obtain ⟨ψ, hψ, hc⟩ := exists_step (h.good m)
  obtain ⟨b, h1, h2, h3, h4⟩ := hc v hv
  refine ⟨b, h1, h2, h3, fun n hn => ⟨(h4 n hn).1, ?_⟩⟩
  rw [← step_unique (h.good m) hψ (h.step m) _ (div_nonneg (h4 n hn).1 (hv.le.trans hn))]
  exact (h4 n hn).2

lemma val_le_horizon (R : Roc) (e : ℕ) : ∀ k n b, val R e (fun n => (n:ℝ)) (k+1) n b ≤ n
  | k, 0, b => by simp
  | k, n+1, 0 => by rw [val_no_budget]; exact_mod_cast Nat.sub_le _ _
  | k, n+1, b+1 => by
      refine (val_step_le (fun n => by positivity) k n b (left_mem_Icc.2 zero_le_one)).trans ?_
      rw [R.zero, sub_zero, one_mul, one_mul, zero_mul, add_zero]
      have h2 := val_le_horizon R e k n (b+1)
      have hn : (n:ℝ) ≤ ((n+1 : ℕ):ℝ) := by push_cast; linarith
      refine max_le ?_ (h2.trans hn)
      cases k with
      | zero => rw [val_zero]
      | succ k => exact (val_le_horizon R e k n (b+1)).trans hn
termination_by k n _ => (k, n)
decreasing_by all_goals simp_wf; omega

/-- **Theorems 2 and 3 (i)** together: the law brackets the value at every horizon and budget -/
theorem value_bounds {R : Roc} {e : ℕ} {φ : ℕ → ℝ → ℝ} (h : IsLaw R e φ) (m T B : ℕ) :
    ((T - m : ℕ):ℝ) * φ (m+1) (B / ((T - m : ℕ):ℝ)) ≤ V R e m T B ∧
    (0 < T → (m + 1) + √(T * Real.log T / 2) ≤ B →
      V R e m T B ≤ T * φ (m+1) ((B - ((m + 1) + √(T * Real.log T / 2))) / T) + 1) :=
  ⟨by have := h.lower_bound (m+1) T B; rwa [Nat.add_sub_add_right] at this, h.upper_bound m⟩

/-- **Theorem 3 (i)**, second form: with reserve `K` the gap to `T φ_m(B/T)` is at most `K T / B + 1` -/
theorem value_gap {R : Roc} {e : ℕ} {φ : ℕ → ℝ → ℝ} (h : IsLaw R e φ) (m : ℕ) {T B : ℕ} (hT : 0 < T)
    (hB : (m + 1) + √(T * Real.log T / 2) ≤ B) :
    V R e m T B ≤ T * φ (m+1) (B / T) + ((m + 1) + √(T * Real.log T / 2)) * T / B + 1 := by
  refine (h.upper_bound m hT hB).trans (add_le_add ?_ le_rfl)
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  set K := ((m:ℝ) + 1) + √(T * Real.log T / 2) with hK
  have hK0 : 0 < K := by positivity
  have hB0 : (0:ℝ) < B := hK0.trans_le hB
  have hc := (h.convex m).2 (mem_Ici.2 (by positivity : (0:ℝ) ≤ B / T)) (mem_Ici.2 le_rfl)
    (div_nonneg (sub_nonneg.2 hB) hB0.le) (div_nonneg hK0.le hB0.le) (by field_simp; ring)
  simp only [smul_eq_mul, mul_zero, add_zero, (h.step m).zero, mul_one] at hc
  have e1 : (B - K) / B * (B / T) = (B - K) / T := by field_simp
  rw [e1] at hc
  have hp := h.nonneg (m+1) (B/T) (by positivity)
  have h1 : (B - K) / B * φ (m+1) (B/T) ≤ φ (m+1) (B/T) :=
    mul_le_of_le_one_left hp ((div_le_one hB0).2 (by linarith))
  have h2 := mul_le_mul_of_nonneg_left (hc.trans (add_le_add h1 le_rfl)) hT'.le
  refine h2.trans (le_of_eq ?_)
  ring

/-- the law is the asymptotic value: if `B_T / T → r` then `V_m(T, B_T) / T → φ_m(r)` -/
theorem value_tendsto {R : Roc} {e : ℕ} {φ : ℕ → ℝ → ℝ} (h : IsLaw R e φ) (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {B : ℕ → ℕ} (hB : Tendsto (fun T => (B T : ℝ) / T) atTop (𝓝 r)) :
    Tendsto (fun T => V R e m T (B T) / T) atTop (𝓝 (φ (m+1) r)) := by
  have hcont := (h.step m).cont r hr
  have cT : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have pos : ∀ᶠ T : ℕ in atTop, m + 1 ≤ T := eventually_ge_atTop _
  have hz : ∀ a : ℝ, Tendsto (fun T : ℕ => a / (T:ℝ)) atTop (𝓝 0) := fun a =>
    tendsto_const_nhds.div_atTop cT
  -- lower side
  have hfr : Tendsto (fun T : ℕ => ((T - m : ℕ):ℝ) / T) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).sub (hz m)
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [pos] with T hT
    have : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    rw [Nat.cast_sub (by omega)]; field_simp
  have hlow : Tendsto (fun T : ℕ => ((T - m : ℕ):ℝ) / T * φ (m+1) (B T / ((T - m : ℕ):ℝ))) atTop
      (𝓝 (φ (m+1) r)) := by
    have h1 : Tendsto (fun T : ℕ => (B T : ℝ) / ((T - m : ℕ):ℝ)) atTop (𝓝 r) := by
      have := hB.div hfr one_ne_zero
      rw [div_one] at this
      refine this.congr' ?_
      filter_upwards [pos] with T hT
      have : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
      simp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ this.ne']
    have h2 : Tendsto (fun T : ℕ => (B T : ℝ) / ((T - m : ℕ):ℝ)) atTop (𝓝[Ici 0] r) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun T => mem_Ici.2 (by positivity)⟩
    simpa using hfr.mul (hcont.tendsto.comp h2)
  have hlow' : ∀ᶠ T : ℕ in atTop, ((T - m : ℕ):ℝ) / T * φ (m+1) (B T / ((T - m : ℕ):ℝ)) ≤ V R e m T (B T) / T := by
    filter_upwards [pos] with T hT
    have : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (value_bounds h m T (B T)).1 this.le
  rcases hr.eq_or_lt with h0 | h0
  · -- no budget to speak of: the value is at most `T`
    subst h0
    rw [(h.step m).zero] at hlow ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hlow' ?_
    filter_upwards [pos] with T hT
    have : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    exact (div_le_one this).2 (val_le_horizon R e m T (B T))
  · have hK : Tendsto (fun T : ℕ => ((m + 1) + √(T * Real.log T / 2)) / (T:ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℕ => Real.log (T:ℝ) / T / 2) atTop (𝓝 0) := by
        have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp cT
        simpa using this.div_const 2
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      have := (hz (m+1)).add h2
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [pos] with T hT
      have hT' : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
      have e1 : √((T:ℝ) * Real.log T / 2) = T * √(Real.log T / T / 2) := by
        rw [← Real.sqrt_sq hT'.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hT'.le]
        congr 1; field_simp
      simp only [Function.comp]; rw [e1]; field_simp
    have hc : Tendsto (fun T : ℕ => ((B T : ℝ) - ((m + 1) + √(T * Real.log T / 2))) / T) atTop (𝓝 r) := by
      have := hB.sub hK
      rw [sub_zero] at this
      exact this.congr fun T => by rw [sub_div]
    have hev : ∀ᶠ T : ℕ in atTop, 0 < ((B T : ℝ) - ((m + 1) + √(T * Real.log T / 2))) / T :=
      hc.eventually_const_lt h0
    have hup : Tendsto (fun T : ℕ => φ (m+1) (((B T : ℝ) - ((m + 1) + √(T * Real.log T / 2))) / T) + 1 / T)
        atTop (𝓝 (φ (m+1) r)) := by
      have := (hcont.tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hc, hev.mono fun T hT => mem_Ici.2 hT.le⟩)).add (hz 1)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup hlow' ?_
    filter_upwards [pos, hev] with T hT hT2
    have hT' : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have h3 := (div_pos_iff_of_pos_right hT').1 hT2
    rw [div_le_iff₀ hT']
    refine ((value_bounds h m T (B T)).2 (by omega) (by linarith)).trans (le_of_eq ?_)
    field_simp

/-- **Corollary 1 (a)**: without a detector and with `d = 1`, `φ₀` inverts `x ↦ 1 - x + x ln x` -/
theorem no_detector_closed_form {φ : ℕ → ℝ → ℝ} (h : IsLaw noDetector 0 φ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    φ 1 (1 - x + x * Real.log x) = x := by
  obtain ⟨b, b0, bc, bd, bv⟩ := budget_curve h 0 hx
  have hg : ∀ y ∈ Icc (0:ℝ) 1, noDetector.g y = y := fun y hy =>
    le_antisymm (noDetector.g_le hy le_rfl) (noDetector.g_mem hy.2).2
  have hd : ∀ n ∈ Ioo x 1, HasDerivAt (fun n => b n - (n - x + x * (Real.log x - Real.log n))) 0 n := by
    intro n hn
    have hn0 : 0 < n := hx.trans hn.1
    have h1 := bd n hn.1
    have hxn : x / n ≤ 1 := (div_le_one hn0).2 hn.1.le
    have hy : 1 - x / n ∈ Icc (0:ℝ) 1 := ⟨by linarith, by have : 0 < x / n := by positivity
                                                          linarith⟩
    rw [h.base, mul_one, max_eq_right hy.1] at h1
    have h2 : noDetector.G 0 (1 - x/n) = 1 - x/n := by unfold Roc.G; rw [hg _ hy]; simp
    rw [h2] at h1
    refine (h1.fun_sub (((hasDerivAt_id n).sub_const x).fun_add
      (((Real.hasDerivAt_log hn0.ne').const_sub (Real.log x)).const_mul x))).congr_deriv ?_
    field_simp; ring
  have hcI : ContinuousOn (fun n => b n - (n - x + x * (Real.log x - Real.log n))) (Icc x 1) := by
    refine (bc.mono Icc_subset_Ici_self).sub (((continuousOn_id.sub continuousOn_const)).add
      (continuousOn_const.mul (continuousOn_const.sub (Real.continuousOn_log.mono fun n hn => ?_))))
    exact (hx.trans_le hn.1).ne'
  have hdiff : DifferentiableOn ℝ (fun n => b n - (n - x + x * (Real.log x - Real.log n))) (interior (Icc x 1)) :=
    fun n hn => by rw [interior_Icc] at hn; exact (hd n hn).differentiableAt.differentiableWithinAt
  have up := monotoneOn_of_deriv_nonneg (convex_Icc x 1) hcI hdiff (fun n hn => by
    rw [interior_Icc] at hn; exact (hd n hn).deriv.ge) (left_mem_Icc.2 hx1) (right_mem_Icc.2 hx1) hx1
  have dn := antitoneOn_of_deriv_nonpos (convex_Icc x 1) hcI hdiff (fun n hn => by
    rw [interior_Icc] at hn; exact (hd n hn).deriv.le) (left_mem_Icc.2 hx1) (right_mem_Icc.2 hx1) hx1
  have h3 : b 1 = 1 - x + x * Real.log x := by
    simp only [b0, Real.log_one, sub_self, sub_zero, mul_zero, add_zero] at up dn; linarith
  have := (bv 1 hx1).2
  rwa [h3, div_one, one_mul] at this

/-- **Theorem 2**, the `Ω(√T)` gap in terms of the law -/
theorem sqrt_gap_law {φ : ℕ → ℝ → ℝ} (h : IsLaw noDetector 0 φ) {T : ℕ} (hT : 0 < T) :
    (√2 - 1) * √T - 2 ≤ V noDetector 0 0 T 1 - T * φ 1 (1 / T) := by
  have hrb : noDetector.rbar 0 = 1 := by
    have := (noDetector.g_mem le_rfl)
    have h1 : noDetector.g 1 = 1 := le_antisymm this.1.2 this.2
    unfold Roc.rbar Roc.G; rw [h1]; simp
  rcases (by omega : T = 1 ∨ 2 ≤ T) with h1 | h1
  · subst h1
    have h2 := val_nonneg (R := noDetector) (e := 0) (ℓ := fun n => (n:ℝ)) (fun n => by positivity) 1 1 1
    rw [Nat.cast_one, div_one, (h.step 0).vanish 1 hrb.le, mul_zero, sub_zero, Real.sqrt_one, mul_one]
    have h3 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    refine le_trans ?_ h2; linarith
  · have hT' : (2:ℝ) ≤ T := by exact_mod_cast h1
    have hr : 1 / (T:ℝ) ∈ Ico 0 (noDetector.rbar 0) := by
      rw [hrb]; exact ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩
    have p := (h.step 0).pos _ hr
    have p1 := (h.step 0).anti (mem_Ici.2 le_rfl) hr.1 hr.1
    rw [(h.step 0).zero] at p1
    refine sqrt_gap hT p p1 ?_
    set x := φ 1 (1/(T:ℝ)) with hx
    have h2 := no_detector_closed_form h p p1
    have h3 : 0 ≤ 1 - x + x * Real.log x := by
      have := Real.one_sub_inv_le_log_of_pos p
      have := mul_le_mul_of_nonneg_left this p.le
      rw [mul_sub, mul_inv_cancel₀ p.ne'] at this; linarith
    have h4 : 1 - x + x * Real.log x < 1 := by
      have := mul_nonpos_of_nonneg_of_nonpos p.le (Real.log_nonpos p.le p1); linarith
    exact (h.step 0).strictAnti.injOn ⟨h3, by rw [hrb]; exact h4⟩ hr (h2.trans hx)
end PacingLaw
