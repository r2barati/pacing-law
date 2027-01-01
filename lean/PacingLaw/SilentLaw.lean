import PacingLaw.Rate
/-! # The silent law (Theorem 5): the function `ζ_m` of equation (6)
`sH y = ∫₀^y sh` with `sh s = G (1 - s^(-1/k))` for `s ≥ 1` and `0` below; `sbeta n v = v * sH (n/v)` is the
budget needed with `n` steps left to hold the loss to `v` when failures go unnoticed. -/
open Set Filter Topology MeasureTheory

namespace PacingLaw
open Roc

/-- burn rate at `n = s v` -/
noncomputable def sh (R : Roc) (e k : ℕ) (s : ℝ) : ℝ := R.G e (1 - (max 1 s) ^ (-(1/(k:ℝ))))
noncomputable def sH (R : Roc) (e k : ℕ) (y : ℝ) : ℝ := ∫ s in (0:ℝ)..y, sh R e k s
noncomputable def sbeta (R : Roc) (e k : ℕ) (n v : ℝ) : ℝ := v * sH R e k (n / v)

section
variable {R : Roc} {e k : ℕ}

lemma sarg_mem (s : ℝ) : 1 - (max 1 s) ^ (-(1/(k:ℝ))) ∈ Icc (0:ℝ) 1 := by
  have h1 : (1:ℝ) ≤ max 1 s := le_max_left _ _
  have h2 : (max 1 s) ^ (-(1/(k:ℝ))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by
    have : (0:ℝ) ≤ 1/k := by positivity
    linarith)
  have h3 : 0 < (max 1 s) ^ (-(1/(k:ℝ))) := Real.rpow_pos_of_pos (by linarith) _
  exact ⟨by linarith, by linarith⟩

lemma sh_nonneg (s : ℝ) : 0 ≤ sh R e k s := G_nonneg (sarg_mem s).2
lemma sh_le (s : ℝ) : sh R e k s ≤ R.rbar e := G_le_rbar (sarg_mem s).2

lemma sh_mono : Monotone (sh R e k) := by
  intro s t h
  refine G_mono ?_ (sarg_mem t).2
  have := Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos (le_max_left 1 s)) (max_le_max le_rfl h)
    (by have : (0:ℝ) ≤ 1/k := by positivity
        linarith : -(1/(k:ℝ)) ≤ 0)
  linarith

lemma sh_cont : Continuous (sh R e k) := by
  refine G_continuousOn.comp_continuous ?_ fun s => (sarg_mem s).2
  refine continuous_const.sub (Continuous.rpow_const (by fun_prop) fun s => Or.inl ?_)
  exact (lt_of_lt_of_le one_pos (le_max_left 1 s)).ne'

lemma sh_zero {s : ℝ} (h : s ≤ 1) : sh R e k s = 0 := by
  unfold sh; rw [max_eq_left h, Real.one_rpow, sub_self, G_zero]

lemma sh_pos (hk : 0 < k) {s : ℝ} (h : 1 < s) : 0 < sh R e k s := by
  have h1 : (max 1 s) ^ (-(1/(k:ℝ))) < 1 := by
    rw [max_eq_right h.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg h (by have : (0:ℝ) < 1/k := by positivity
                                                  linarith)
  have := G_strict (R := R) (e := e) le_rfl (sub_pos.2 h1) (sarg_mem s).2
  rwa [G_zero] at this

lemma sH_deriv (y : ℝ) : HasDerivAt (sH R e k) (sh R e k y) y :=
  intervalIntegral.integral_hasDerivAt_right (sh_cont.intervalIntegrable _ _)
    (sh_cont.stronglyMeasurableAtFilter _ _) sh_cont.continuousAt

lemma sH_cont : Continuous (sH R e k) := continuous_iff_continuousAt.2 fun y => (sH_deriv y).continuousAt

/-- `sH` lies above its tangents -/
lemma sH_tangent (y z : ℝ) : sH R e k y + sh R e k y * (z - y) ≤ sH R e k z := by
  have h1 : sH R e k z - sH R e k y = ∫ s in y..z, sh R e k s :=
    intervalIntegral.integral_interval_sub_left (sh_cont.intervalIntegrable _ _) (sh_cont.intervalIntegrable _ _)
  rcases le_total y z with h | h
  · have := intervalIntegral.integral_mono_on (μ := volume) h (intervalIntegrable_const (c := sh R e k y))
      (sh_cont.intervalIntegrable _ _) fun s hs => sh_mono hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
  · have := intervalIntegral.integral_mono_on (μ := volume) h (sh_cont.intervalIntegrable _ _)
      (intervalIntegrable_const (c := sh R e k y)) fun s hs => sh_mono hs.2
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_symm y z] at this; linarith

lemma sH_zero {y : ℝ} (h : y ≤ 1) : sH R e k y = 0 := by
  have h0 : sH R e k 1 = 0 := by
    unfold sH
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun s hs => ?_]
    · simp
    · rw [uIcc_of_le zero_le_one] at hs; exact sh_zero hs.2
  have h1 := sH_tangent (R := R) (e := e) (k := k) y 1
  have h2 := sH_tangent (R := R) (e := e) (k := k) 1 y
  rw [sh_zero h] at h1; rw [sh_zero le_rfl] at h2; linarith

lemma sH_nonneg (y : ℝ) : 0 ≤ sH R e k y := by
  have := sH_tangent (R := R) (e := e) (k := k) 1 y
  rw [sh_zero le_rfl, sH_zero le_rfl] at this; linarith

/-- `sH y ≤ y sh y` -/
lemma sH_le (y : ℝ) : sH R e k y ≤ y * sh R e k y := by
  have := sH_tangent (R := R) (e := e) (k := k) y 0
  rw [sH_zero zero_le_one] at this; linarith

lemma sH_le_sub {y : ℝ} : sH R e k y ≤ (y - 1) * sh R e k y := by
  have := sH_tangent (R := R) (e := e) (k := k) y 1
  rw [sH_zero le_rfl] at this; linarith

lemma sH_pos (hk : 0 < k) {y : ℝ} (h : 1 < y) : 0 < sH R e k y := by
  have h1 := sH_tangent (R := R) (e := e) (k := k) ((1+y)/2) y
  have h2 := sH_nonneg (R := R) (e := e) (k := k) ((1+y)/2)
  have h3 := mul_pos (sh_pos (R := R) (e := e) hk (by linarith : 1 < (1+y)/2)) (by linarith : 0 < y - (1+y)/2)
  linarith

/-- the quadratic lower bound behind the modulus of continuity -/
lemma sH_quad (hk : 0 < k) {y : ℝ} (h : 1 ≤ y) : R.κ * (y-1)^2 ≤ 2 * ((1+e) * k) * y * sH R e k y := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hy : 0 < y := by linarith
  have hκ := R.κ_pos
  set c := R.κ / ((1+e) * k * y) with hc
  have hc0 : 0 < c := by positivity
  have hs : ∀ s ∈ Icc 1 y, c * (s - 1) ≤ sh R e k s := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hb := rpow_one_add_le_one_add_mul_self (s := s⁻¹ - 1) (p := 1/(k:ℝ))
      (by have := inv_pos.2 hs0; linarith) (by positivity)
      ((div_le_one hk').2 (by exact_mod_cast hk))
    rw [add_sub_cancel, Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le] at hb
    have m := sarg_mem (k := k) s
    unfold sh Roc.G
    rw [max_eq_right hs.1] at m ⊢
    have h1 := R.g_ge m.2
    have h2 := den_pos (R := R) (e := e) m.2
    have h3 := (R.g_mem m.2).1
    rw [le_div_iff₀ h2]
    have h4 : 1 + e * R.g (1 - s ^ (-(1/(k:ℝ)))) ≤ 1 + e := by
      have : (0:ℝ) ≤ e := by positivity
      nlinarith [h3.2]
    have h5 : c * (s-1) * (1+e) ≤ R.κ * ((1 - s⁻¹) / k) := by
      have : 1 - s⁻¹ = (s-1)/s := by field_simp
      rw [this, hc]
      have e1 : R.κ / ((1+e) * k * y) * (s-1) * (1+e) = R.κ * (s-1) / k * (1/y) := by field_simp
      have e2 : R.κ * ((s-1)/s/k) = R.κ * (s-1) / k * (1/s) := by field_simp
      rw [e1, e2]
      have := sub_nonneg.2 hs.1
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hs0 hs.2) (by positivity)
    have h6 : R.κ * ((1 - s⁻¹) / k) ≤ R.κ * (1 - s ^ (-(1/(k:ℝ)))) := by
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      have : (1 - s⁻¹)/(k:ℝ) = -(1/(k:ℝ) * (s⁻¹ - 1)) := by ring
      linarith
    have h7 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hc0.le (sub_nonneg.2 hs.1))
    linarith
  have h1 : sH R e k y = ∫ s in (1:ℝ)..y, sh R e k s := by
    have := intervalIntegral.integral_interval_sub_left (μ := volume) (a := 0) (b := y) (c := 1)
      (sh_cont (R := R) (e := e) (k := k) |>.intervalIntegrable _ _) (sh_cont.intervalIntegrable _ _)
    have h0 := sH_zero (R := R) (e := e) (k := k) le_rfl
    unfold sH at h0 ⊢; rw [h0, sub_zero] at this; exact this
  have h2 := intervalIntegral.integral_mono_on (μ := volume) h
    ((by fun_prop : Continuous fun s : ℝ => c * (s-1)).intervalIntegrable _ _)
    (sh_cont.intervalIntegrable _ _) hs
  have h3 : ∫ s in (1:ℝ)..y, c * (s-1) = c * ((y-1)^2/2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [h3, ← h1] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * ((1+e) * k) * y)
  refine le_trans (le_of_eq ?_) h4
  rw [hc]; field_simp

/-! ### The budget function `sbeta` -/

lemma sbeta_nonneg {n v : ℝ} (hv : 0 < v) : 0 ≤ sbeta R e k n v := mul_nonneg hv.le (sH_nonneg _)

lemma sbeta_zero {n v : ℝ} (hv : 0 < v) (h : n ≤ v) : sbeta R e k n v = 0 := by
  unfold sbeta; rw [sH_zero ((div_le_one hv).2 h), mul_zero]

/-- supporting planes: `sbeta` is jointly convex, non-increasing in `v`, with slope `sh (n/v)` in `n` -/
lemma sbeta_plane {n v n' v' : ℝ} (hv : 0 < v) (hv' : 0 < v') :
    sbeta R e k n v + sh R e k (n/v) * (n' - n) -
      ((n/v) * sh R e k (n/v) - sH R e k (n/v)) * (v' - v) ≤ sbeta R e k n' v' := by
  have h := mul_le_mul_of_nonneg_left (sH_tangent (R := R) (e := e) (k := k) (n/v) (n'/v')) hv'.le
  refine le_trans (le_of_eq ?_) h
  unfold sbeta
  have e1 : v' * (n'/v') = n' := by field_simp
  have e2 : v * (n/v) = n := by field_simp
  linear_combination (-sh R e k (n/v)) * e1 + (sh R e k (n/v)) * e2

lemma sbeta_quad (hk : 0 < k) {n v : ℝ} (hv : 0 < v) (h : v ≤ n) :
    R.κ * (n - v)^2 ≤ 2 * ((1+e) * k) * n * sbeta R e k n v := by
  have h1 := mul_le_mul_of_nonneg_left (sH_quad (R := R) (e := e) hk ((one_le_div hv).2 h)) (sq_nonneg v)
  unfold sbeta
  calc R.κ * (n-v)^2 = v^2 * (R.κ * (n/v - 1)^2) := by field_simp
    _ ≤ _ := h1
    _ = _ := by field_simp

lemma sbeta_smul {n v c : ℝ} (hc : 0 < c) : sbeta R e k (c*n) (c*v) = c * sbeta R e k n v := by
  unfold sbeta; rw [mul_div_mul_left _ _ hc.ne']; ring

lemma sbeta_anti {n v v' : ℝ} (hv : 0 < v) (h : v ≤ v') : sbeta R e k n v' ≤ sbeta R e k n v := by
  have h1 := sbeta_plane (R := R) (e := e) (k := k) (n := n) (n' := n) (hv.trans_le h) hv
  have h2 := sub_nonneg.2 (sH_le (R := R) (e := e) (k := k) (n/v'))
  nlinarith

lemma sbeta_strict (hk : 0 < k) {n v v' : ℝ} (hv : 0 < v) (hn : v < n) (h : v < v') :
    sbeta R e k n v' < sbeta R e k n v := by
  have hv' := hv.trans h
  rcases le_or_gt n v' with h0 | h0
  · rw [sbeta_zero hv' h0]
    exact mul_pos hv (sH_pos hk ((one_lt_div hv).2 hn))
  · have h1 := sbeta_plane (R := R) (e := e) (k := k) (n := n) (n' := n) hv' hv
    have h2 := sH_le_sub (R := R) (e := e) (k := k) (y := n/v')
    have h3 := sh_pos (R := R) (e := e) hk ((one_lt_div hv').2 h0)
    nlinarith

/-- `sbeta` along the diagonal: giving up `x` steps costs at most `x` in loss -/
lemma sbeta_shift {n v x : ℝ} (hv : 0 < v) (hx : 0 ≤ x) : sbeta R e k (n+x) (v+x) ≤ sbeta R e k n v := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, add_zero, add_zero]
  have hvx : 0 < v + x := by linarith
  have h1 := sbeta_plane (R := R) (e := e) (k := k) (n := n+x) (n' := n) hvx hv
  have h2 := sbeta_plane (R := R) (e := e) (k := k) (n := n+x) (n' := x) hvx h0
  rw [sbeta_zero h0 le_rfl] at h2
  have e1 : (v+x) * ((n+x)/(v+x)) = n+x := by field_simp
  have e2 : sbeta R e k (n+x) (v+x) = (v+x) * sH R e k ((n+x)/(v+x)) := rfl
  rw [e2] at h1 h2 ⊢
  generalize sH R e k ((n+x)/(v+x)) = A at *
  generalize sh R e k ((n+x)/(v+x)) = D at *
  generalize (n+x)/(v+x) = Y at *
  have e3 : (v+x) * Y * D = (n+x) * D := by rw [e1]
  linarith

lemma sbeta_convex {v₁ v₂ a b : ℝ} (n : ℝ) (h1 : 0 < v₁) (h2 : 0 < v₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sbeta R e k n (a*v₁+b*v₂) ≤ a * sbeta R e k n v₁ + b * sbeta R e k n v₂ := by
  have hv : 0 < a*v₁+b*v₂ := by
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_add] at hab; rw [← h, hab]; linarith
    · have := mul_pos h h1; have := mul_nonneg hb h2.le; linarith
  have p1 := mul_le_mul_of_nonneg_left (sbeta_plane (R := R) (e := e) (k := k) (n := n) (n' := n) hv h1) ha
  have p2 := mul_le_mul_of_nonneg_left (sbeta_plane (R := R) (e := e) (k := k) (n := n) (n' := n) hv h2) hb
  generalize (n/(a*v₁+b*v₂)) * sh R e k (n/(a*v₁+b*v₂)) - sH R e k (n/(a*v₁+b*v₂)) = s at *
  have hb' : b = 1 - a := by linarith
  subst hb'; nlinarith

/-- the integral of equation (6) -/
lemma sbeta_eq_integral {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    sbeta R e k 1 x = ∫ u in x..1, R.G e (1 - (x/u) ^ (1/(k:ℝ))) := by
  have h1 : ∫ u in x..1, R.G e (1 - (x/u) ^ (1/(k:ℝ))) = ∫ u in x..1, sh R e k (u/x) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hx1] at hu
    have hu0 : 0 < u := hx.trans_le hu.1
    simp only [sh]
    rw [max_eq_right ((one_le_div hx).2 hu.1), Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
      inv_div]
  rw [h1, intervalIntegral.integral_comp_div _ hx.ne', smul_eq_mul, div_self hx.ne']
  unfold sbeta sH
  congr 1
  have := intervalIntegral.integral_interval_sub_left (μ := volume) (a := 0) (b := 1/x) (c := 1)
    (sh_cont (R := R) (e := e) (k := k) |>.intervalIntegrable _ _) (sh_cont.intervalIntegrable _ _)
  have h0 := sH_zero (R := R) (e := e) (k := k) le_rfl
  unfold sH at h0; rw [h0, sub_zero] at this; exact this

/-- small losses need almost the full rate `r̄` -/
lemma sbeta_reach (hk : 0 < k) {r : ℝ} (hr : r < R.rbar e) : ∃ x, 0 < x ∧ x < 1 ∧ r < sbeta R e k 1 x := by
  have h1 : Tendsto (sh R e k) atTop (𝓝 (R.rbar e)) := by
    have h2 : Tendsto (fun s : ℝ => 1 - (max 1 s) ^ (-(1/(k:ℝ)))) atTop (𝓝 1) := by
      have h3 : Tendsto (fun s : ℝ => max 1 s) atTop atTop :=
        tendsto_atTop_mono (fun s => le_max_right 1 s) tendsto_id
      have := (tendsto_rpow_neg_atTop (y := 1/(k:ℝ)) (by positivity)).comp h3
      simpa using this.const_sub 1
    have h4 := G_continuousOn (R := R) (e := e) 1 (mem_Iic.2 le_rfl)
    exact h4.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall fun s => (sarg_mem s).2⟩)
  obtain ⟨s, hs, hs1⟩ := ((h1.eventually_const_lt hr).and (eventually_gt_atTop 1)).exists
  have h5 : Tendsto (fun x : ℝ => (1 - s*x) * sh R e k s) (𝓝[>] 0) (𝓝 (sh R e k s)) := by
    have : Continuous fun x : ℝ => (1 - s*x) * sh R e k s := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨x, ⟨hx, hx1⟩, hx0⟩ := ((h5.eventually_const_lt hs).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos))).and self_mem_nhdsWithin |>.exists
  have hx0' : 0 < x := hx0
  refine ⟨x, hx0', hx1, hx.trans_le ?_⟩
  have h6 := mul_le_mul_of_nonneg_left (sH_tangent (R := R) (e := e) (k := k) s (1/x)) hx0'.le
  have h7 := mul_nonneg hx0'.le (sH_nonneg (R := R) (e := e) (k := k) s)
  have e1 : x * (sH R e k s + sh R e k s * (1/x - s)) = x * sH R e k s + (1 - s*x) * sh R e k s := by
    field_simp
  rw [e1] at h6; unfold sbeta; linarith

lemma sbeta_le_rbar {n v : ℝ} (hv : 0 < v) (hn : 0 ≤ n) : sbeta R e k n v ≤ n * R.rbar e := by
  have h1 := mul_le_mul_of_nonneg_left (sH_le (R := R) (e := e) (k := k) (n/v)) hv.le
  have h2 := mul_le_mul_of_nonneg_left (sh_le (R := R) (e := e) (k := k) (n/v)) hn
  have e1 : v * (n/v * sh R e k (n/v)) = n * sh R e k (n/v) := by field_simp
  unfold sbeta; linarith

lemma sbeta_lt_rbar (hk : 0 < k) {v : ℝ} (hv : 0 < v) : sbeta R e k 1 v < R.rbar e := by
  have hv2 : 0 < v/2 := half_pos hv
  have h1 := sbeta_le_rbar (R := R) (e := e) (k := k) (n := 1) hv2 zero_le_one
  rcases le_or_gt 1 v with h | h
  · rw [sbeta_zero hv h]; exact rbar_pos
  · have := sbeta_strict (R := R) (e := e) hk hv2 (by linarith : v/2 < 1) (half_lt_self hv); linarith

/-- `ζ` solves equation (6) (`k = m + 1`) -/
structure IsSilent (R : Roc) (e k : ℕ) (ζ : ℝ → ℝ) : Prop where
  pos : ∀ r ∈ Ico 0 (R.rbar e), 0 < ζ r ∧ ζ r ≤ 1
  eq : ∀ r ∈ Ico 0 (R.rbar e), r = ∫ u in (ζ r)..1, R.G e (1 - (ζ r / u) ^ (1/(k:ℝ)))
  vanish : ∀ r, R.rbar e ≤ r → ζ r = 0

theorem exists_silent (R : Roc) (e : ℕ) (hk : 0 < k) : ∃ ζ, IsSilent R e k ζ := by
  have key : ∀ r ∈ Ico 0 (R.rbar e), ∃ x, 0 < x ∧ x ≤ 1 ∧ sbeta R e k 1 x = r := by
    intro r hr
    obtain ⟨x, hx, hx1, hr'⟩ := sbeta_reach (R := R) (e := e) hk hr.2
    have hc : ContinuousOn (sbeta R e k 1) (Icc x 1) := by
      refine continuousOn_id.mul (sH_cont.comp_continuousOn (continuousOn_const.div continuousOn_id ?_))
      exact fun y hy => (hx.trans_le hy.1).ne'
    have := intermediate_value_Icc' hx1.le hc
    rw [sbeta_zero one_pos le_rfl] at this
    obtain ⟨y, hy, h⟩ := this ⟨hr.1, hr'.le⟩
    exact ⟨y, hx.trans_le hy.1, hy.2, h⟩
  choose! z hz using key
  refine ⟨fun r => if r < R.rbar e then z r else 0, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · simp only [hr.2, ite_true]; exact ⟨(hz r hr).1, (hz r hr).2.1⟩
  · simp only [hr.2, ite_true]
    rw [← sbeta_eq_integral (hz r hr).1 (hz r hr).2.1]; exact (hz r hr).2.2.symm
  · simp only [not_lt.2 hr, ite_false]

namespace IsSilent
variable {ζ : ℝ → ℝ}

lemma beta_eq (h : IsSilent R e k ζ) {r : ℝ} (hr : r ∈ Ico 0 (R.rbar e)) :
    sbeta R e k 1 (ζ r) = r := by
  rw [sbeta_eq_integral (h.pos r hr).1 (h.pos r hr).2]; exact (h.eq r hr).symm

lemma nonneg (h : IsSilent R e k ζ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ζ r := by
  rcases lt_or_ge r (R.rbar e) with h1 | h1
  · exact (h.pos r ⟨hr, h1⟩).1.le
  · exact (h.vanish r h1).ge

/-- `ζ r ≤ v` exactly when the budget `r` suffices for loss `v` -/
lemma le_iff (h : IsSilent R e k ζ) (hk : 0 < k) {r v : ℝ} (hr : 0 ≤ r) (hv : 0 < v) :
    ζ r ≤ v ↔ sbeta R e k 1 v ≤ r := by
  rcases lt_or_ge r (R.rbar e) with h1 | h1
  · have hp := h.pos r ⟨hr, h1⟩
    have he := h.beta_eq ⟨hr, h1⟩
    constructor
    · intro hle; rw [← he]; exact sbeta_anti hp.1 hle
    · intro hle; by_contra hc; push Not at hc
      have := sbeta_strict (R := R) (e := e) hk hv (hc.trans_le hp.2) hc
      linarith
  · rw [h.vanish r h1]
    exact ⟨fun _ => (sbeta_lt_rbar hk hv).le.trans h1, fun _ => hv.le⟩

lemma le_iff_scaled (h : IsSilent R e k ζ) (hk : 0 < k) {T B v : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (hv : 0 < v) :
    T * ζ (B/T) ≤ v ↔ sbeta R e k T v ≤ B := by
  have h1 : sbeta R e k T v = T * sbeta R e k 1 (v/T) := by
    rw [← sbeta_smul hT, mul_one, mul_div_cancel₀ _ hT.ne']
  rw [mul_comm, ← le_div_iff₀ hT, h.le_iff hk (div_nonneg hB hT.le) (div_pos hv hT), h1, le_div_iff₀ hT, mul_comm]

theorem unique (h : IsSilent R e k ζ) (hk : 0 < k) {ζ' : ℝ → ℝ} (h' : IsSilent R e k ζ') {r : ℝ} (hr : 0 ≤ r) :
    ζ' r = ζ r := by
  rcases lt_or_ge r (R.rbar e) with h1 | h1
  · have hm : r ∈ Ico 0 (R.rbar e) := ⟨hr, h1⟩
    exact le_antisymm ((h'.le_iff hk hr (h.pos r hm).1).2 (h.beta_eq hm).le)
      ((h.le_iff hk hr (h'.pos r hm).1).2 (h'.beta_eq hm).le)
  · rw [h.vanish r h1, h'.vanish r h1]

lemma zero (h : IsSilent R e k ζ) (hk : 0 < k) : ζ 0 = 1 := by
  have hm : (0:ℝ) ∈ Ico 0 (R.rbar e) := ⟨le_rfl, rbar_pos⟩
  have hp := h.pos 0 hm
  refine hp.2.antisymm (not_lt.1 fun hc => ?_)
  have h1 := mul_pos hp.1 (sH_pos (R := R) (e := e) hk ((one_lt_div hp.1).2 hc))
  have h2 := h.beta_eq hm
  unfold sbeta at h2; linarith

theorem strictAnti (h : IsSilent R e k ζ) : StrictAntiOn ζ (Icc 0 (R.rbar e)) := by
  intro r hr s hs hrs
  have hm : r ∈ Ico 0 (R.rbar e) := ⟨hr.1, hrs.trans_le hs.2⟩
  rcases hs.2.eq_or_lt with h1 | h1
  · rw [h1, h.vanish _ le_rfl]; exact (h.pos r hm).1
  · by_contra hc; push Not at hc
    have h2 := sbeta_anti (R := R) (e := e) (k := k) (n := 1) (h.pos r hm).1 hc
    rw [h.beta_eq hm, h.beta_eq ⟨hs.1, h1⟩] at h2; linarith

theorem convex (h : IsSilent R e k ζ) (hk : 0 < k) : ConvexOn ℝ (Ici 0) ζ := by
  refine ⟨convex_Ici 0, fun r hr s hs a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have pr : 0 < ζ r + ε := by have := h.nonneg (mem_Ici.1 hr); linarith
  have ps : 0 < ζ s + ε := by have := h.nonneg (mem_Ici.1 hs); linarith
  have c1 := (h.le_iff hk hr pr).1 (by linarith)
  have c2 := (h.le_iff hk hs ps).1 (by linarith)
  have c := sbeta_convex (R := R) (e := e) (k := k) 1 pr ps ha hb hab
  have e1 : a * (ζ r + ε) + b * (ζ s + ε) = a * ζ r + b * ζ s + ε := by linear_combination ε * hab
  rw [← e1]
  have hv : 0 < a * (ζ r + ε) + b * (ζ s + ε) := by
    rw [e1]; have := mul_nonneg ha (h.nonneg hr); have := mul_nonneg hb (h.nonneg hs); linarith
  refine (h.le_iff hk (add_nonneg (mul_nonneg ha hr) (mul_nonneg hb hs)) hv).2 (c.trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left c1 ha) (mul_le_mul_of_nonneg_left c2 hb)

end IsSilent
end
end PacingLaw
