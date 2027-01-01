import PacingLaw.SilentLower
import PacingLaw.SilentUpper
import PacingLaw.Main
/-! # Theorem 5 in one place
`Z D e m T B` is the value when tolerated failures go unnoticed; `ζ` solves equation (6) with `k = m + 1`. -/
open Set Filter Topology MeasureTheory

namespace PacingLaw
open Roc Silent

/-- least worst-case loss over all defenders with at most `B` checks, any memory and any use of the scores -/
noncomputable def Z {R : Roc} {Ω : Type} [MeasurableSpace Ω] (D : Detector R Ω) (e m T B : ℕ) : ℝ :=
  sInf {x | ∃ (S : Type) (_ : MeasurableSpace S) (π : Silent.Policy Ω S) (s : S),
    π.bud s ≤ B ∧ loss D π e (m+1) T s = x}

section
variable {R : Roc} {e : ℕ} {Ω : Type} [MeasurableSpace Ω] (D : Detector R Ω)

/-- **Theorem 5**, the function `ζ_m`: it exists, is unique, decreasing and convex, with `ζ_m 0 = 1` -/
theorem silent_law (R : Roc) (e m : ℕ) : ∃ ζ, IsSilent R e (m+1) ζ ∧
    (∀ ζ', IsSilent R e (m+1) ζ' → ∀ r, 0 ≤ r → ζ' r = ζ r) ∧ ζ 0 = 1 ∧
    StrictAntiOn ζ (Icc 0 (R.rbar e)) ∧ ConvexOn ℝ (Ici 0) ζ := by
  obtain ⟨ζ, h⟩ := exists_silent R e (Nat.succ_pos m)
  exact ⟨ζ, h, fun ζ' h' r hr => h.unique (Nat.succ_pos m) h' hr, h.zero (Nat.succ_pos m), h.strictAnti,
    h.convex (Nat.succ_pos m)⟩

/-- **Theorem 5**, both bounds, with the constants of the paper -/
theorem silent_bounds {ζ : ℝ → ℝ} {m : ℕ} (h : IsSilent R e (m+1) ζ) {T : ℕ} (hT : 0 < T) (B : ℕ) :
    T * ζ (B/T) - (2 * (e+1) + ((m:ℝ)+1)^2 / (2 * R.κ^m)) * √T ≤ Z D e m T B ∧
    Z D e m T B ≤ T * ζ (B/T) + 2 * √((e+1) * (m+1) / R.κ) * (T:ℝ)^(3/4:ℝ) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hz : 0 ≤ ζ (B/T) := h.nonneg (by positivity)
  constructor
  · refine le_csInf ?_ ?_
    · exact ⟨_, ℕ × ℕ, inferInstance, silentPolicy D e (m+1) 1, (T, B), le_rfl, rfl⟩
    · rintro x ⟨S, _, π, s, hs, rfl⟩; exact lower D π h hT hs
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hv : 0 < T * ζ (B/T) + ε := by positivity
    have h1 := (h.le_iff_scaled (Nat.succ_pos m) hT' (Nat.cast_nonneg B) hv).1 (by linarith)
    have h2 := upper D (e := e) (Nat.succ_pos m) hv hT h1
    have h3 : Z D e m T B ≤ loss D (silentPolicy D e (m+1) (T * ζ (B/T) + ε)) e (m+1) T (T, B) := by
      refine csInf_le ⟨0, ?_⟩ ⟨ℕ × ℕ, inferInstance, _, (T, B), le_rfl, rfl⟩
      rintro x ⟨S, _, π, s, _, rfl⟩; exact loss_nonneg D π _ _ _
    push_cast at h2
    rw [add_comm (1:ℝ) (e:ℝ)] at h2
    linarith

/-- the silent law is the asymptotic value: if `B_T / T → r` then `Z_m(T, B_T) / T → ζ_m(r)` -/
theorem silent_tendsto {ζ : ℝ → ℝ} {m : ℕ} (h : IsSilent R e (m+1) ζ) {r : ℝ} (hr : 0 < r) {B : ℕ → ℕ}
    (hB : Tendsto (fun T => (B T : ℝ) / T) atTop (𝓝 r)) :
    Tendsto (fun T => Z D e m T (B T) / T) atTop (𝓝 (ζ r)) := by
  have cT : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc : ContinuousAt ζ r :=
    (((h.convex (Nat.succ_pos m)).subset Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi).continuousAt
      (Ioi_mem_nhds hr)
  have h0 := hc.tendsto.comp hB
  have p1 : Tendsto (fun T : ℕ => (T:ℝ)^(-(1/2):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp cT
  have p2 : Tendsto (fun T : ℕ => (T:ℝ)^(-(1/4):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp cT
  have l := h0.sub (p1.const_mul (2 * (e+1) + ((m:ℝ)+1)^2 / (2 * R.κ^m)))
  have u := h0.add (p2.const_mul (2 * √((e+1) * (m+1) / R.κ)))
  rw [mul_zero, sub_zero] at l
  rw [mul_zero, add_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with T hT
    have hT' : (0:ℝ) < T := by exact_mod_cast hT
    rw [le_div_iff₀ hT']
    refine le_trans (le_of_eq ?_) (silent_bounds D h hT (B T)).1
    have e1 : (T:ℝ)^(-(1/2):ℝ) * T = √T := by
      rw [Real.sqrt_eq_rpow]; nth_rewrite 2 [← Real.rpow_one (T:ℝ)]; rw [← Real.rpow_add hT']; norm_num
    simp only [Function.comp]
    rw [sub_mul, mul_assoc, e1]; ring
  · filter_upwards [eventually_gt_atTop 0] with T hT
    have hT' : (0:ℝ) < T := by exact_mod_cast hT
    rw [div_le_iff₀ hT']
    refine (silent_bounds D h hT (B T)).2.trans (le_of_eq ?_)
    have e1 : (T:ℝ)^(-(1/4):ℝ) * T = (T:ℝ)^(3/4:ℝ) := by
      nth_rewrite 2 [← Real.rpow_one (T:ℝ)]; rw [← Real.rpow_add hT']; norm_num
    simp only [Function.comp]
    linear_combination (-(2 * √((e+1) * (m+1) / R.κ))) * e1
end

/-! ### The cost of silence -/
section
variable {R : Roc} {e : ℕ} {φ : ℕ → ℝ → ℝ}

/-- vigilance of the law at buffer `m` against the geometric mean over the buffers -/
lemma IsLaw.le_pow (h : IsLaw R e φ) {r : ℝ} (hr : r ∈ Ioo 0 (R.rbar e)) : ∀ m,
    φ (m+1) r ≤ IsLaw.P φ m r ^ (m+1) ∧ (0 < m → φ (m+1) r < IsLaw.P φ m r ^ (m+1))
  | 0 => by
      refine ⟨le_of_eq ?_, fun h => absurd h (lt_irrefl 0)⟩
      simp [IsLaw.P, h.base]
  | m+1 => by
      have hr' : r ∈ Ico 0 (R.rbar e) := ⟨hr.1.le, hr.2⟩
      have ih := (h.le_pow hr m).1
      have p0 := h.P_pos m hr'
      have p1 := h.P_pos (m+1) hr'
      have esc := h.escalation m hr
      have e1 : φ (m+1+1) r = IsLaw.P φ (m+1) r * φ (m+1) r := by
        unfold IsLaw.P; rw [div_mul_cancel₀ _ (h.pos (m+1) r hr').ne']
      have h1 : φ (m+1+1) r < IsLaw.P φ (m+1) r ^ (m+1+1) := by
        rw [e1, pow_succ' _ (m+1)]
        exact mul_lt_mul_of_pos_left (ih.trans_lt (pow_lt_pow_left₀ esc p0.le (Nat.succ_ne_zero m))) p1
      exact ⟨h1.le, fun _ => h1⟩

/-- **Theorem 5**: `ζ_0 = φ_0`, and `ζ_m > φ_m` strictly inside for every buffer `m ≥ 1` -/
theorem silence_costs (h : IsLaw R e φ) {m : ℕ} {ζ : ℝ → ℝ} (hζ : IsSilent R e (m+1) ζ) {r : ℝ}
    (hr : r ∈ Ioo 0 (R.rbar e)) : (m = 0 → ζ r = φ (m+1) r) ∧ (0 < m → φ (m+1) r < ζ r) := by
  have hr' : r ∈ Ico 0 (R.rbar e) := ⟨hr.1.le, hr.2⟩
  set x := φ (m+1) r with hx
  have hx0 : 0 < x := h.pos (m+1) r hr'
  have hx1 : x < 1 := by
    have := (h.step m).strictAnti ⟨le_rfl, rbar_pos⟩ hr' hr.1
    rwa [(h.step m).zero] at this
  obtain ⟨b, b0, bc, bd, bv⟩ := budget_curve h m hx0
  -- the curve passes through `r` at `n = 1`
  have hb1 : b 1 = r := by
    have h1 := bv 1 hx1.le
    rw [div_one, one_mul] at h1
    have hlt : b 1 < R.rbar e := by
      by_contra hc; push Not at hc
      rw [(h.step m).vanish _ hc] at h1; linarith [h1.2]
    exact (h.step m).strictAnti.injOn ⟨h1.1, hlt⟩ hr' (h1.2.trans hx)
  -- burn rates along the curve
  have rates : ∀ n, x < n → ∃ a, HasDerivAt b a n ∧ (m = 0 → a = sh R e (m+1) (n/x)) ∧
      a ≤ sh R e (m+1) (n/x) ∧ (0 < m → a < sh R e (m+1) (n/x)) := by
    intro n hn
    have hn0 : 0 < n := hx0.trans hn
    obtain ⟨hb, hv⟩ := bv n hn.le
    set ρ := b n / n with hρ
    have hφ : φ (m+1) ρ = x / n := by rw [eq_div_iff hn0.ne', mul_comm]; exact hv
    have hxn : x / n < 1 := (div_lt_one hn0).2 hn
    have hxn0 : 0 < x / n := div_pos hx0 hn0
    have hρm : ρ ∈ Ioo 0 (R.rbar e) := by
      constructor
      · refine (div_nonneg hb hn0.le).lt_of_ne fun hc => ?_
        rw [hρ, ← hc, (h.step m).zero] at hφ; linarith
      · by_contra hc; push Not at hc
        rw [(h.step m).vanish _ hc] at hφ; linarith
    have hP : x / (n * φ m ρ) = IsLaw.P φ m ρ := by unfold IsLaw.P; rw [hφ, div_div]
    have hρm' : ρ ∈ Ico 0 (R.rbar e) := ⟨hρm.1.le, hρm.2⟩
    have hP0 := h.P_pos m hρm'
    have hP1 := h.P_le_one m hρm'
    have hd := bd n hn
    rw [hP, max_eq_right (by linarith)] at hd
    set z := (n/x) ^ (-(1/((m+1 : ℕ):ℝ))) with hz
    have hnx : 1 < n / x := (one_lt_div hx0).2 hn
    have hz0 : 0 < z := Real.rpow_pos_of_pos (by linarith) _
    have hzk : z^(m+1) = x / n := by
      rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have : -(1/((m+1 : ℕ):ℝ)) * ((m+1 : ℕ):ℝ) = -1 := by
        have : (((m+1 : ℕ):ℝ)) ≠ 0 := by positivity
        field_simp
      rw [this, Real.rpow_neg_one, inv_div]
    have hsh : sh R e (m+1) (n/x) = R.G e (1 - z) := by unfold sh; rw [max_eq_right hnx.le]
    have hle := h.le_pow hρm m
    rw [hφ, ← hzk] at hle
    have hz1 : z ≤ IsLaw.P φ m ρ := le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) hP0.le hle.1
    refine ⟨_, hd, fun hm => ?_, ?_, fun hm => ?_⟩
    · subst hm
      rw [hsh]; congr 2
      rw [zero_add, pow_one] at hzk
      rw [hzk, ← hφ]; simp [IsLaw.P, h.base]
    · rw [hsh]; exact G_mono (by linarith) (by linarith)
    · rw [hsh]
      exact G_strict (by linarith) (by linarith [lt_of_pow_lt_pow_left₀ (m+1) hP0.le (hle.2 hm)]) (by linarith)
  -- compare with the silent budget
  set s := fun n => sbeta R e (m+1) n x with hs
  have sd : ∀ n, HasDerivAt s (sh R e (m+1) (n/x)) n := fun n => by
    have h1 := ((sH_deriv (R := R) (e := e) (k := m+1) (n/x)).comp n ((hasDerivAt_id n).div_const x)).const_mul x
    refine h1.congr_deriv ?_
    field_simp
  have sc : Continuous s := continuous_iff_continuousAt.2 fun n => (sd n).continuousAt
  have s0 : s x = 0 := sbeta_zero hx0 le_rfl
  have hcont : ContinuousOn (fun n => s n - b n) (Icc x 1) := sc.continuousOn.sub (bc.mono Icc_subset_Ici_self)
  have hdiff : DifferentiableOn ℝ (fun n => s n - b n) (interior (Icc x 1)) := fun n hn => by
    rw [interior_Icc] at hn
    obtain ⟨a, ha, -⟩ := rates n hn.1
    exact ((sd n).sub ha).differentiableAt.differentiableWithinAt
  have hder : ∀ n ∈ interior (Icc x 1), ∃ a, HasDerivAt b a n ∧ deriv (fun n => s n - b n) n = sh R e (m+1) (n/x) - a ∧
      (m = 0 → a = sh R e (m+1) (n/x)) ∧ a ≤ sh R e (m+1) (n/x) ∧ (0 < m → a < sh R e (m+1) (n/x)) := fun n hn => by
    rw [interior_Icc] at hn
    obtain ⟨a, ha, h1, h2, h3⟩ := rates n hn.1
    exact ⟨a, ha, ((sd n).sub ha).deriv, h1, h2, h3⟩
  have up := monotoneOn_of_deriv_nonneg (convex_Icc x 1) hcont hdiff (fun n hn => by
    obtain ⟨a, -, h1, -, h2, -⟩ := hder n hn; rw [h1]; linarith) (left_mem_Icc.2 hx1.le) (right_mem_Icc.2 hx1.le) hx1.le
  simp only [s0, b0, sub_zero, hb1] at up
  constructor
  · intro hm
    have dn := antitoneOn_of_deriv_nonpos (convex_Icc x 1) hcont hdiff (fun n hn => by
      obtain ⟨a, -, h1, h2, -, -⟩ := hder n hn; rw [h1, h2 hm]; linarith) (left_mem_Icc.2 hx1.le)
      (right_mem_Icc.2 hx1.le) hx1.le
    simp only [s0, b0, sub_zero, hb1] at dn
    have hsr' : s 1 = r := by linarith
    have hsr : sbeta R e (m+1) 1 x = r := hsr'
    refine le_antisymm ((hζ.le_iff (Nat.succ_pos m) hr.1.le hx0).2 hsr.le) ?_
    by_contra hc; push Not at hc
    have h1 := sbeta_strict (R := R) (e := e) (Nat.succ_pos m) (hζ.pos r hr').1 (hc.trans hx1) hc
    rw [hζ.beta_eq hr'] at h1; exact absurd hsr h1.ne
  · intro hm
    have st := strictMonoOn_of_deriv_pos (convex_Icc x 1) hcont (fun n hn => by
      obtain ⟨a, -, h1, -, -, h2⟩ := hder n hn; rw [h1]; linarith [h2 hm]) (left_mem_Icc.2 hx1.le)
      (right_mem_Icc.2 hx1.le) hx1
    simp only [s0, b0, sub_zero, hb1] at st
    by_contra hc; push Not at hc
    have h1 := (hζ.le_iff (Nat.succ_pos m) hr.1.le hx0).1 hc
    have h2 : sbeta R e (m+1) 1 x = s 1 := rfl
    linarith

/-- silence costs `Θ(T)`: the two values differ by a positive fraction of the horizon in the limit -/
theorem silence_costs_linear {Ω : Type} [MeasurableSpace Ω] (D : Detector R Ω) (h : IsLaw R e φ) {m : ℕ}
    (hm : 0 < m) {ζ : ℝ → ℝ} (hζ : IsSilent R e (m+1) ζ) {r : ℝ} (hr : r ∈ Ioo 0 (R.rbar e)) {B : ℕ → ℕ}
    (hB : Tendsto (fun T => (B T : ℝ) / T) atTop (𝓝 r)) :
    0 < ζ r - φ (m+1) r ∧
    Tendsto (fun T => (Z D e m T (B T) - V R e m T (B T)) / T) atTop (𝓝 (ζ r - φ (m+1) r)) :=
  ⟨sub_pos.2 ((silence_costs h hζ hr).2 hm),
    ((silent_tendsto D hζ hr.1 hB).sub (value_tendsto h m hr.1.le hB)).congr fun T => by rw [sub_div]⟩

/-- the setting is not empty: without a detector (one uninformative score) -/
noncomputable def noScore : Detector noDetector Unit where
  μ := Measure.dirac ()
  prob := inferInstance
  L := fun _ => 1
  meas := measurable_const
  nonneg := fun _ => zero_le_one
  bdd := fun _ => by simp [noDetector]
  mass := by simp
  sound := fun t _ _ => by simp [noDetector]
  attain := fun q hq => ⟨fun _ => q, measurable_const, fun _ => hq, by simp, by simp [noDetector]⟩
end
end PacingLaw
