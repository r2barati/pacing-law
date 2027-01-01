import PacingLaw.Silent
/-! # Silent failures: the upper bound of Theorem 5
The defender checks at the rate of the silent law, which depends only on the clock, until its budget is gone. -/
open Set MeasureTheory

namespace PacingLaw
namespace Silent
open Roc

/-- `√D ≤ ¾ s + D²/(4 s³)` -/
lemma sqrt_le_sq {D s : ℝ} (hD : 0 ≤ D) (hs : 0 < s) : √D ≤ 3/4 * s + D^2 / (4 * s^3) := by
  set y := √D with hy
  have hy2 : D = y^2 := (Real.sq_sqrt hD).symm
  have h : 3/4 * s + D^2/(4*s^3) - y = (y - s)^2 * (y^2 + 2*y*s + 3*s^2) / (4*s^3) := by
    rw [hy2]; field_simp; ring
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have : 0 ≤ (y - s)^2 * (y^2 + 2*y*s + 3*s^2) / (4*s^3) := by positivity
  linarith

/-- second moment of one step of the budget deviation -/
lemma second_moment {q a e z x y : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (he : 0 ≤ e) (ha : 0 ≤ a) (hae : e * a ≤ 1)
    (hqa : q * (1 - e*a) = a) (hx : x ≤ z - a) (hy : y ≤ z + 1 - (1+e)*a) :
    (1-q) * (max 0 x)^2 + q * (max 0 y)^2 ≤ (max 0 z)^2 + 1/4 := by
  have key : ∀ {t d : ℝ}, t ≤ z + d → (max 0 t)^2 ≤ (max 0 z + d)^2 := by
    intro t d h
    rcases le_total t 0 with h0 | h0
    · rw [max_eq_left h0]; simpa using sq_nonneg (max 0 z + d)
    · rw [max_eq_right h0]
      exact pow_le_pow_left₀ h0 (h.trans (by linarith [le_max_right 0 z])) 2
  have h1 := mul_le_mul_of_nonneg_left (key (d := -a) (by linarith : x ≤ z + -a)) (sub_nonneg.2 hq.2)
  have h2 := mul_le_mul_of_nonneg_left (key (d := 1-(1+e)*a) (by linarith : y ≤ z + (1-(1+e)*a))) hq.1
  set Z := max 0 z
  have h3' : ∀ r, q * r = a → (1-q) * (Z + -a)^2 + q * (Z + (r - a))^2 = Z^2 + q*(1-q)*r^2 := by
    rintro r rfl; ring
  have h3 := h3' _ hqa
  rw [show 1 - e*a - a = 1 - (1+e)*a by ring] at h3
  have h4 : (1-e*a)^2 ≤ 1 := pow_le_one₀ (by linarith) (by have := mul_nonneg he ha; linarith)
  have h5 : q*(1-q) ≤ 1/4 := by nlinarith [sq_nonneg (q - 1/2)]
  have h6 : q*(1-q)*(1-e*a)^2 ≤ 1/4 * 1 :=
    mul_le_mul h5 h4 (sq_nonneg _) (by norm_num)
  linarith

section
variable {R : Roc} {Ω : Type} [MeasurableSpace Ω] (D : Detector R Ω)

/-- share of the horizon kept by one hidden strike: `min 1 (v/n)^(1/k)` -/
noncomputable def keepz (k : ℕ) (v : ℝ) (n : ℕ) : ℝ := (max 1 ((n:ℝ)/v)) ^ (-(1/(k:ℝ)))

lemma keepz_mem (k : ℕ) (v : ℝ) (n : ℕ) : keepz k v n ∈ Icc (0:ℝ) 1 := by
  have := sarg_mem (k := k) ((n:ℝ)/v)
  exact ⟨by unfold keepz; linarith [this.2], by unfold keepz; linarith [this.1]⟩

/-- the silent law as a policy; its memory is the clock and the budget -/
noncomputable def silentPolicy (e k : ℕ) (v : ℝ) : Policy Ω (ℕ × ℕ) where
  δ := fun s x => if s.2 = 0 then 0 else
    (D.attain (R.g (1 - keepz k v s.1)) (R.g_mem (sarg_mem _).2).1).choose x
  next := fun s _ c => if c then (s.1 - 1 - e, s.2 - 1) else (s.1 - 1, s.2)
  bud := fun s => s.2
  δ_meas := by
    refine measurable_from_prod_countable_right fun s => ?_
    by_cases h : s.2 = 0
    · simp only [Function.uncurry, h, ite_true]; exact measurable_const
    · simp only [Function.uncurry, h, ite_false]
      exact (D.attain _ (R.g_mem (sarg_mem _).2).1).choose_spec.1
  next_meas := fun c => (Measurable.of_discrete (f := fun s : ℕ × ℕ =>
    if c then (s.1 - 1 - e, s.2 - 1) else (s.1 - 1, s.2))).comp measurable_fst
  δ_mem := fun s x => by
    by_cases h : s.2 = 0
    · simp [h]
    · simp only [h, ite_false]
      exact (D.attain _ (R.g_mem (sarg_mem _).2).1).choose_spec.2.1 x
  spend := fun s x h => by
    by_cases h0 : s.2 = 0
    · simp [h0] at h
    · simp only [ite_true]; omega
  keep := fun s x => by simp

lemma loss_le_horizon {e : ℕ} {S : Type} [MeasurableSpace S] (π : Policy Ω S) :
    ∀ k n s, loss D π e (k+1) n s ≤ n
  | k, 0, s => by rw [loss_done]; simp
  | k, n+1, s => by
      rw [loss_step]; push_cast
      refine max_le ?_ ?_
      · have hb : ∀ s, loss D π e k n s ≤ n + 1 := fun s => by
          cases k with
          | zero => rw [loss_zero]
          | succ k => exact (loss_le_horizon π k n s).trans (by linarith)
        have h1 := strike_mono D π (nice_loss (e := e) D π k n) (Nice.const ((n:ℝ)+1)) s fun x => hb _
        have h2 := strike_smul_one D π ((n:ℝ)+1) s
        rw [h2] at h1
        have h3 := (strike_one_mem D π s).2
        have : (0:ℝ) ≤ n + 1 := by positivity
        nlinarith
      · have h1 := calm_mono D π (nice_loss (e := e) D π (k+1) n) (nice_loss (e := e) D π (k+1) (n-e))
          (Nice.const (n:ℝ)) (Nice.const (n:ℝ)) s (fun x => loss_le_horizon π k n _)
          (fun x _ => (loss_le_horizon π k (n-e) _).trans (by exact_mod_cast Nat.sub_le n e))
        rw [calm_const] at h1; linarith
termination_by k n _ => (k, n)
decreasing_by all_goals simp_wf; omega

section
variable (e k : ℕ) (v : ℝ)

lemma silent_calm (u w : ℕ × ℕ → ℝ) (n b : ℕ) : calm D (silentPolicy D e k v) u w (n+1, b+1) =
    (1 - R.g (1 - keepz k v (n+1))) * u (n, b+1) + R.g (1 - keepz k v (n+1)) * w (n-e, b) := by
  have hp := D.prob
  obtain ⟨h1, h2, h3, -⟩ := (D.attain (R.g (1 - keepz k v (n+1))) (R.g_mem (sarg_mem _).2).1).choose_spec
  unfold calm silentPolicy
  simp only [Nat.succ_ne_zero, ite_false, ite_true, Nat.add_sub_cancel, Bool.false_eq_true]
  set t := (D.attain (R.g (1 - keepz k v (n+1))) (R.g_mem (sarg_mem _).2).1).choose
  have i1 : Integrable t D.μ := integrable_of_bdd D h1 1 fun x => by
    rw [abs_of_nonneg (h2 x).1]; exact (h2 x).2
  have i2 : Integrable (fun x => (1 - t x) * u (n, b+1)) D.μ := ((integrable_const (1:ℝ)).sub i1).mul_const _
  rw [integral_add i2 (i1.mul_const _), integral_mul_const,
    integral_mul_const, integral_sub (integrable_const _) i1, h3]
  simp

lemma silent_strike (u : ℕ × ℕ → ℝ) (n b : ℕ) : strike D (silentPolicy D e k v) u (n+1, b+1) =
    (1 - R.f (R.g (1 - keepz k v (n+1)))) * u (n, b+1) := by
  have hp := D.prob
  obtain ⟨h1, h2, h3, h4⟩ := (D.attain (R.g (1 - keepz k v (n+1))) (R.g_mem (sarg_mem _).2).1).choose_spec
  unfold strike silentPolicy
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Bool.false_eq_true]
  set t := (D.attain (R.g (1 - keepz k v (n+1))) (R.g_mem (sarg_mem _).2).1).choose
  have i1 : Integrable D.L D.μ := integrable_of_bdd D D.meas (1/R.κ) fun x => by
    rw [abs_of_nonneg (D.nonneg x)]; exact L_le D x
  have i0 : Integrable t D.μ := integrable_of_bdd D h1 1 fun x => by
    rw [abs_of_nonneg (h2 x).1]; exact (h2 x).2
  have i2 : Integrable (fun x => D.L x * t x) D.μ :=
    i0.bdd_mul (c := 1/R.κ) D.meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (D.nonneg x)]; exact L_le D x)
  rw [← h4, integral_congr_ae (g := fun x => (D.L x - D.L x * t x) * u (n, b+1))
    (Filter.Eventually.of_forall fun x => by simp only; ring), integral_mul_const, integral_sub i1 i2, D.mass]

/-- what `j` more strikes can still take: `n min(1, v/n)^(j/k)` -/
noncomputable def level (j n : ℕ) : ℝ := n * keepz k v n ^ j

variable {e k v}

lemma keepz_pow (hk : 0 < k) (hv : 0 < v) (n : ℕ) : n * keepz k v n ^ k = min (n:ℝ) v := by
  have hm : (0:ℝ) < max 1 ((n:ℝ)/v) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 : keepz k v n ^ k = (max 1 ((n:ℝ)/v))⁻¹ := by
    unfold keepz
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    have : -(1/(k:ℝ)) * k = -1 := by field_simp
    rw [this, Real.rpow_neg_one]
  rw [h1]
  rcases le_total (n:ℝ) v with h | h
  · rw [max_eq_left ((div_le_one hv).2 h), min_eq_left h]; simp
  · have hn : (0:ℝ) < n := hv.trans_le h
    rw [max_eq_right ((one_le_div hv).2 h), min_eq_right h, inv_div]; field_simp

lemma keepz_pos (n : ℕ) : 0 < keepz k v n :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _

lemma keepz_anti (hv : 0 < v) {n n' : ℕ} (h : n ≤ n') : keepz k v n' ≤ keepz k v n := by
  have h' : (n:ℝ) ≤ n' := by exact_mod_cast h
  refine Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le_max le_rfl (div_le_div_of_nonneg_right h' hv.le)) ?_
  have : (0:ℝ) ≤ 1/k := by positivity
  linarith

lemma level_mono (hk : 0 < k) (hv : 0 < v) {j n n' : ℕ} (hj : j ≤ k) (h : n ≤ n') : level k v j n ≤ level k v j n' := by
  have e1 : ∀ n, level k v j n = min (n:ℝ) v * (keepz k v n)⁻¹ ^ (k-j) := fun n => by
    have := keepz_pos (k := k) (v := v) n
    rw [← keepz_pow hk hv, level]
    have h2 : keepz k v n ^ k = keepz k v n ^ j * keepz k v n ^ (k-j) := by rw [← pow_add]; congr 1; omega
    rw [h2, inv_pow]; field_simp
  rw [e1, e1]
  have h' : (n:ℝ) ≤ n' := by exact_mod_cast h
  refine mul_le_mul (min_le_min h' le_rfl) ?_ (pow_nonneg (inv_nonneg.2 (keepz_pos _).le) _)
    (le_min (by positivity) hv.le)
  exact pow_le_pow_left₀ (inv_nonneg.2 (keepz_pos _).le)
    (inv_anti₀ (keepz_pos _) (keepz_anti hv h)) _

lemma level_ge (hk : 0 < k) (hv : 0 < v) {j : ℕ} (hj : j ≤ k) (n : ℕ) : min (n:ℝ) v ≤ level k v j n := by
  rw [← keepz_pow hk hv]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (keepz_mem k v n).1 (keepz_mem k v n).2 hj) (by positivity)

variable (R e k v) in
/-- budget deviation, with the slack `d a` that turns it into a supermartingale -/
noncomputable def dev (n b : ℕ) : ℝ := sbeta R e k n v - b + (1+e) * sh R e k (n/v)

lemma dev_step (hv : 0 < v) (n b : ℕ) :
    dev R e k v n (b+1) ≤ dev R e k v (n+1) (b+1) - sh R e k (((n+1 : ℕ):ℝ)/v) ∧
    dev R e k v (n-e) b ≤ dev R e k v (n+1) (b+1) + 1 - (1+e) * sh R e k (((n+1 : ℕ):ℝ)/v) := by
  have he : (0:ℝ) ≤ e := by positivity
  constructor
  · have h1 := sbeta_plane (R := R) (e := e) (k := k) (n := n) (n' := ((n+1 : ℕ):ℝ)) hv hv
    have h2 : sh R e k ((n:ℝ)/v) ≤ sh R e k (((n+1 : ℕ):ℝ)/v) :=
      sh_mono (div_le_div_of_nonneg_right (by push_cast; linarith) hv.le)
    have h3 := mul_le_mul_of_nonneg_left h2 he
    unfold dev
    push_cast at h1 h2 h3 ⊢
    linarith
  · unfold dev
    rcases le_or_gt e n with hen | hen
    · have h1 := sbeta_plane (R := R) (e := e) (k := k) (n := ((n-e : ℕ):ℝ)) (n' := ((n+1 : ℕ):ℝ)) hv hv
      rw [Nat.cast_sub hen] at h1 ⊢
      push_cast at h1 ⊢
      linarith
    · have h0 : n - e = 0 := by omega
      rw [h0]
      have h1 := sbeta_nonneg (R := R) (e := e) (k := k) (n := ((n+1 : ℕ):ℝ)) hv
      rw [sbeta_zero hv (by push_cast; exact hv.le), sh_zero (by simp)]
      push_cast at h1 ⊢
      linarith

/-- the potential -/
lemma silent_potential (hk : 0 < k) (hv : 0 < v) {T : ℕ} {s : ℝ} (hs : 0 < s) :
    ∀ j n b, j + 1 ≤ k → n ≤ T → loss D (silentPolicy D e k v) e (j+1) n (n, b) ≤ level k v (j+1) n +
      √(2 * ((1+e) * k) * T / R.κ) * (3/4 * s + ((max 0 (dev R e k v n b))^2 + n/4) / (4 * s^3))
  | j, 0, b, hj, hn => by
      rw [loss_done]
      have : level k v (j+1) 0 = 0 := by simp [level]
      rw [this]; positivity
  | j, n+1, 0, hj, hn => by
      have hκ := R.κ_pos
      refine (loss_le_horizon D _ j (n+1) _).trans ?_
      set C := √(2 * ((1+e) * k) * T / R.κ) with hC
      have hC0 : 0 ≤ C := Real.sqrt_nonneg _
      have h1 := level_ge hk hv hj (n+1)
      rcases le_total (((n+1 : ℕ)):ℝ) v with h | h
      · rw [min_eq_left h] at h1
        have : 0 ≤ C * (3/4 * s + ((max 0 (dev R e k v (n+1) 0))^2 + ((n+1 : ℕ):ℝ)/4) / (4 * s^3)) := by positivity
        linarith
      · rw [min_eq_right h] at h1
        have hq := sbeta_quad (R := R) (e := e) hk hv h
        set β := sbeta R e k ((n+1 : ℕ):ℝ) v with hβ
        have hβ0 : 0 ≤ β := sbeta_nonneg hv
        have h2 : (((n+1 : ℕ):ℝ) - v) ≤ C * √β := by
          rw [hC, ← Real.sqrt_mul (by positivity)]
          refine Real.le_sqrt_of_sq_le ?_
          rw [div_mul_eq_mul_div, le_div_iff₀ hκ, mul_comm]
          refine hq.trans ?_
          have : (((n+1 : ℕ)):ℝ) ≤ T := by exact_mod_cast hn
          gcongr
        have h3 : β ≤ max 0 (dev R e k v (n+1) 0) := by
          refine le_max_of_le_right ?_
          have := mul_nonneg (by positivity : (0:ℝ) ≤ 1+e) (sh_nonneg (R := R) (e := e) (k := k) (((n+1 : ℕ):ℝ)/v))
          unfold dev; push_cast at *; linarith
        have h4 := sqrt_le_sq hβ0 hs
        have h5 : β^2/(4*s^3) ≤ ((max 0 (dev R e k v (n+1) 0))^2 + ((n+1 : ℕ):ℝ)/4) / (4 * s^3) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have := pow_le_pow_left₀ hβ0 h3 2
          have : (0:ℝ) ≤ ((n+1 : ℕ):ℝ)/4 := by positivity
          linarith
        have h6 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add_right h5 _)) hC0
        linarith
  | j, n+1, b+1, hj, hn => by
      set C := √(2 * ((1+e) * k) * T / R.κ) with hC
      have hC0 : 0 ≤ C := Real.sqrt_nonneg _
      set z := keepz k v (n+1) with hz
      have hzm := keepz_mem k v (n+1)
      have hm := R.g_mem (by linarith [hzm.1] : 1 - z ≤ 1)
      set q := R.g (1 - z) with hq
      set a := sh R e k (((n+1 : ℕ):ℝ)/v) with ha
      have haq : a = q / (1 + e*q) := rfl
      have ha0 : 0 ≤ a := sh_nonneg _
      obtain ⟨d1, d2⟩ := dev_step (R := R) (e := e) (k := k) hv n b
      rw [← ha] at d1 d2
      have hs3 : 0 < 4 * s^3 := by positivity
      -- the extra term after any step
      set W : ℕ → ℕ → ℝ := fun n b => C * (3/4 * s + ((max 0 (dev R e k v n b))^2 + (n:ℝ)/4) / (4 * s^3)) with hW
      have hW0 : ∀ n b, 0 ≤ W n b := fun n b => by simp only [hW]; positivity
      have hWm : W n (b+1) ≤ W (n+1) (b+1) := by
        simp only [hW]
        have : max 0 (dev R e k v n (b+1)) ≤ max 0 (dev R e k v (n+1) (b+1)) := max_le_max le_rfl (by linarith)
        have := pow_le_pow_left₀ (le_max_left _ _) this 2
        gcongr
        exact Nat.le_succ n
      rw [loss_step]
      refine max_le ?_ ?_
      · rw [silent_strike]
        have h1 : loss D (silentPolicy D e k v) e j n (n, b+1) ≤ level k v j (n+1) + W (n+1) (b+1) := by
          cases j with
          | zero =>
            rw [loss_zero]; have := hW0 (n+1) (b+1); simp only [level, pow_zero, mul_one]; push_cast; linarith
          | succ j =>
            have := silent_potential (T := T) hk hv hs j n (b+1) (by omega) (by omega)
            exact this.trans (add_le_add (level_mono hk hv (by omega) (Nat.le_succ n)) hWm)
        have h2 : 1 - R.f q ≤ z := by linarith [hm.2]
        have h3 := R.le_one q hm.1
        have h4 : 0 ≤ level k v j (n+1) := mul_nonneg (by positivity) (pow_nonneg hzm.1 _)
        have h5 : level k v (j+1) (n+1) = z * level k v j (n+1) := by simp only [level, pow_succ]; ring
        rw [h5]
        calc (1 - R.f q) * loss D (silentPolicy D e k v) e j n (n, b+1)
            ≤ (1 - R.f q) * (level k v j (n+1) + W (n+1) (b+1)) := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = (1 - R.f q) * level k v j (n+1) + (1 - R.f q) * W (n+1) (b+1) := by ring
          _ ≤ z * level k v j (n+1) + 1 * W (n+1) (b+1) :=
              add_le_add (mul_le_mul_of_nonneg_right h2 h4)
                (mul_le_mul_of_nonneg_right (by linarith [R.nonneg hm.1]) (hW0 _ _))
          _ = _ := by rw [one_mul]
      · rw [silent_calm]
        have h1 := silent_potential (T := T) hk hv hs j n (b+1) hj (by omega)
        have h2 := silent_potential (T := T) hk hv hs j (n-e) b hj (by omega)
        have l1 := level_mono (k := k) (v := v) (j := j+1) hk hv hj (Nat.le_succ n)
        have l2 := level_mono (k := k) (v := v) (j := j+1) hk hv hj (by omega : n - e ≤ n + 1)
        have he : (0:ℝ) ≤ e := by positivity
        have hden : 0 < 1 + e*q := by have := mul_nonneg he hm.1.1; linarith
        have h3 := second_moment (e := e) hm.1 he ha0
          (by rw [haq, mul_div_assoc', div_le_one hden]; linarith)
          (by rw [haq, eq_div_iff hden.ne', mul_assoc, sub_mul, mul_assoc, div_mul_cancel₀ _ hden.ne']; ring) d1 d2
        have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left l1 _)) (sub_nonneg.2 hm.1.2)
        have h5 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left l2 _)) hm.1.1
        refine (add_le_add h4 h5).trans ?_
        have hne : ((n-e : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n e
        have h6 : (1-q) * (((max 0 (dev R e k v n (b+1)))^2 + (n:ℝ)/4) / (4*s^3)) +
            q * (((max 0 (dev R e k v (n-e) b))^2 + ((n-e : ℕ):ℝ)/4) / (4*s^3)) ≤
            ((max 0 (dev R e k v (n+1) (b+1)))^2 + ((n+1 : ℕ):ℝ)/4) / (4*s^3) := by
          rw [mul_div_assoc', mul_div_assoc', ← add_div]
          refine div_le_div_of_nonneg_right ?_ hs3.le
          have := mul_le_mul_of_nonneg_left hne hm.1.1
          push_cast; linarith
        have h7 := mul_le_mul_of_nonneg_left h6 hC0
        linarith
termination_by j n _ => (j, n)
decreasing_by all_goals simp_wf; omega

/-- **Theorem 5, upper bound**: any loss `v` that the silent law affords is reached up to `2 √(dk/κ) T^(3/4)` -/
theorem upper (hk : 0 < k) (hv : 0 < v) {T B : ℕ} (hT : 0 < T) (hB : sbeta R e k T v ≤ B) :
    loss D (silentPolicy D e k v) e k T (T, B) ≤ v + 2 * √((1+e) * k / R.κ) * (T:ℝ)^(3/4:ℝ) := by
  have hκ := R.κ_pos
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  set t := (T:ℝ)^(1/4:ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hT' _
  have ht4 : t^4 = T := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hT'.le]; norm_num
  have h2 : √(2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < √(2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  set s := √2 * t with hs
  have hs0 : 0 < s := mul_pos h2p ht0
  have hs4 : s^4 = 4 * T := by
    rw [hs, mul_pow, ht4]
    have : √(2:ℝ)^4 = (√2^2)^2 := by ring
    rw [this, h2]; norm_num
  have h := silent_potential (R := R) (e := e) D hk hv (T := T) hs0 j T B le_rfl le_rfl
  refine h.trans (add_le_add ?_ ?_)
  · rw [level, keepz_pow hk hv]; exact min_le_right _ _
  · set C := √(2 * ((1+e) * ((j+1 : ℕ):ℝ)) * T / R.κ) with hC
    have hdev : max 0 (dev R e (j+1) v T B) ≤ 1 := by
      refine max_le zero_le_one ?_
      have a1 := mul_le_mul_of_nonneg_left (sh_le (R := R) (e := e) (k := j+1) ((T:ℝ)/v)) (by positivity : (0:ℝ) ≤ 1+e)
      have a2 := rbar_le (R := R) (e := e)
      unfold dev; linarith
    have h3 : ((max 0 (dev R e (j+1) v T B))^2 + (T:ℝ)/4) / (4 * s^3) ≤ 1/4 * s := by
      rw [div_le_iff₀ (by positivity)]
      have a1 := pow_le_one₀ (n := 2) (le_max_left _ _) hdev
      have a2 : 1/4 * s * (4*s^3) = s^4 := by ring
      rw [a2, hs4]; linarith
    have h4 : C * (3/4 * s + ((max 0 (dev R e (j+1) v T B))^2 + (T:ℝ)/4) / (4 * s^3)) ≤ C * s :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    refine h4.trans (le_of_eq ?_)
    have e1 : C = √2 * √((1+e) * ((j+1 : ℕ):ℝ) / R.κ) * t^2 := by
      have : t^2 = √T := by
        rw [← ht4, show t^4 = (t^2)^2 by ring, Real.sqrt_sq (by positivity)]
      rw [this, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity), hC]
      congr 1; field_simp
    have e2 : (T:ℝ)^(3/4:ℝ) = t^3 := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hT'.le]; norm_num
    rw [e1, e2, hs]
    linear_combination (√((1+e) * ((j+1 : ℕ):ℝ) / R.κ) * t^3) * h2
end
end
end Silent
end PacingLaw
