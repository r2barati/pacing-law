import PacingLaw.Main
/-! # Corollary 1 (b) and (c): closed forms at `m = 0`
Both integrate the budget curve of equation (3) at level `x = φ₀(r)` from `n = x` to `n = 1`. -/
open Set Filter Topology

namespace PacingLaw
open Roc

/-- **Corollary 1 (c)**: without a detector and with radius `d = e + 1`,
`d r = 1 - φ₀ - (φ₀/d) ln((d - (d-1) φ₀)/φ₀)`, i.e. `φ₀` inverts this map -/
theorem radius_closed_form {e : ℕ} {φ : ℕ → ℝ → ℝ} (h : IsLaw noDetector e φ) {x : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1) :
    φ 1 ((1 - x - x / (e+1) * Real.log (((e+1) - e*x) / x)) / (e+1)) = x := by
  obtain ⟨b, b0, bc, bd, bv⟩ := budget_curve h 0 hx
  have hg : ∀ y ∈ Icc (0:ℝ) 1, noDetector.g y = y := fun y hy =>
    le_antisymm (noDetector.g_le hy le_rfl) (noDetector.g_mem hy.2).2
  set d : ℝ := (e:ℝ) + 1 with hdd
  have he : (0:ℝ) ≤ e := by positivity
  have hd0 : 0 < d := by positivity
  have hpos : ∀ n, x ≤ n → 0 < d*n - e*x := fun n hn => by
    have : d*n - e*x = n + e*(n-x) := by rw [hdd]; ring
    rw [this]; have := mul_nonneg he (sub_nonneg.2 hn); linarith
  set F : ℝ → ℝ := fun n => n/d - x/d^2 * Real.log (d*n - e*x) with hF
  have hd : ∀ n ∈ Ioo x 1, HasDerivAt (fun n => b n - F n) 0 n := by
    intro n hn
    have hn0 : 0 < n := hx.trans hn.1
    have h1 := bd n hn.1
    have hxn : x / n ≤ 1 := (div_le_one hn0).2 hn.1.le
    have hy : 1 - x / n ∈ Icc (0:ℝ) 1 := ⟨by linarith, by have : 0 < x / n := by positivity
                                                          linarith⟩
    rw [h.base, mul_one, max_eq_right hy.1] at h1
    have hp := hpos n hn.1.le
    have h2 : noDetector.G e (1 - x/n) = (n - x) / (d*n - e*x) := by
      unfold Roc.G; rw [hg _ hy]
      have : (1:ℝ) + e * (1 - x/n) ≠ 0 := by
        have := mul_nonneg he hy.1; linarith
      field_simp; rw [hdd]; ring
    rw [h2] at h1
    have hl : HasDerivAt (fun n => Real.log (d*n - e*x)) (d / (d*n - e*x)) n := by
      have := (((hasDerivAt_id n).const_mul d).sub_const (e*x)).log (by simp; exact hp.ne')
      simpa using this
    have hFd : HasDerivAt F (1/d - x/d^2 * (d / (d*n - e*x))) n :=
      ((hasDerivAt_id n).div_const d).sub (hl.const_mul (x/d^2))
    refine (h1.sub hFd).congr_deriv ?_
    have hD := hp.ne'
    have hd1 : d ≠ 0 := hd0.ne'
    have key : ∀ D d' : ℝ, D ≠ 0 → d' ≠ 0 → D = d'*n - e*x → d' = e+1 →
        (n-x)/D - (1/d' - x/d'^2*(d'/D)) = 0 := by
      intro D d' hD hd' hDe hde
      rw [show (n-x)/D - (1/d' - x/d'^2*(d'/D)) = ((n-x)*d' - D + x)/(d'*D) by field_simp; ring, hDe, hde,
        div_eq_zero_iff]
      left; ring
    exact key _ _ hD hd1 rfl hdd
  have hcF : ContinuousOn F (Icc x 1) := by
    refine (continuousOn_id.div_const d).sub (continuousOn_const.mul ?_)
    refine Real.continuousOn_log.comp (by fun_prop) (fun n hn => ?_)
    exact (hpos n hn.1).ne'
  have hcI : ContinuousOn (fun n => b n - F n) (Icc x 1) := (bc.mono Icc_subset_Ici_self).sub hcF
  have hdiff : DifferentiableOn ℝ (fun n => b n - F n) (interior (Icc x 1)) :=
    fun n hn => by rw [interior_Icc] at hn; exact (hd n hn).differentiableAt.differentiableWithinAt
  have up := monotoneOn_of_deriv_nonneg (convex_Icc x 1) hcI hdiff (fun n hn => by
    rw [interior_Icc] at hn; exact (hd n hn).deriv.ge) (left_mem_Icc.2 hx1) (right_mem_Icc.2 hx1) hx1
  have dn := antitoneOn_of_deriv_nonpos (convex_Icc x 1) hcI hdiff (fun n hn => by
    rw [interior_Icc] at hn; exact (hd n hn).deriv.le) (left_mem_Icc.2 hx1) (right_mem_Icc.2 hx1) hx1
  have h3 : b 1 = F 1 - F x := by
    simp only [b0] at up dn; linarith
  have h4 : F 1 - F x = (1 - x - x / (e+1) * Real.log (((e+1) - e*x) / x)) / (e+1) := by
    have e1 : d*x - e*x = x := by rw [hdd]; ring
    have h5 : 0 < (e:ℝ) + 1 - e*x := by have := hpos 1 hx1; rw [hdd] at this; linarith
    simp only [hF, mul_one, e1]
    rw [Real.log_div h5.ne' hx.ne', hdd]
    field_simp; ring
  have := (bv 1 hx1).2
  rwa [h3, h4, div_one, one_mul] at this
/-! ### Corollary 1 (b): a binary alert -/

/-- `ψ(z) = 1 - z + z ln z` for `z < 1`, `0` for `z ≥ 1` -/
noncomputable def psi (z : ℝ) : ℝ := if z < 1 then 1 - z + z * Real.log z else 0

/-- the ROC curve of a binary alert with false-alarm rate `α` and recall `β`: the concave hull of
`(0,0)`, `(α,β)`, `(1,1)` -/
noncomputable def alert {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) : Roc where
  f := fun q => min (β/α * q) (β + (1-β) * (q-α) / (1-α))
  concave := ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => by
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul]
    apply le_min
    · calc a * min (β/α * x) (β + (1-β) * (x-α) / (1-α)) + (1-a) * min (β/α * y) (β + (1-β) * (y-α) / (1-α))
          ≤ a * (β/α * x) + (1-a) * (β/α * y) :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
              (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
        _ = β/α * (a * x + (1-a) * y) := by ring
    · calc a * min (β/α * x) (β + (1-β) * (x-α) / (1-α)) + (1-a) * min (β/α * y) (β + (1-β) * (y-α) / (1-α))
          ≤ a * (β + (1-β) * (x-α) / (1-α)) + (1-a) * (β + (1-β) * (y-α) / (1-α)) :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
        _ = β + (1-β) * ((a * x + (1-a) * y) - α) / (1-α) := by ring⟩
  zero := by
    have h1 : (0:ℝ) < 1 - α := by linarith
    have : β + (1-β) * (0-α) / (1-α) = (β-α)/(1-α) := by field_simp; ring
    simp only [mul_zero]; rw [this]
    exact min_eq_left (div_nonneg (by linarith) h1.le)
  one := by
    have h1 : (0:ℝ) < 1 - α := by linarith
    have : β + (1-β) * (1-α) / (1-α) = 1 := by field_simp; ring
    simp only [mul_one]; rw [this]
    exact min_eq_right ((one_le_div hα).2 (by linarith))
  le_one := fun q hq => by
    have h1 : (0:ℝ) < 1 - α := by linarith
    refine (min_le_right _ _).trans ?_
    have : (1-β) * (q-α) / (1-α) ≤ 1 - β := by
      rw [div_le_iff₀ h1]; nlinarith [hq.2]
    linarith
  κ := α / β
  κ_pos := div_pos hα (hα.trans hαβ)
  lik := fun q _ => by
    have hβ0 : 0 < β := hα.trans hαβ
    calc α / β * min (β/α * q) (β + (1-β) * (q-α) / (1-α)) ≤ α / β * (β/α * q) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (div_pos hα hβ0).le
      _ = q := by field_simp

section
variable {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)

/-- the inverse ROC of the alert: `g(y) = (α/β) y + (β-α)/(β(1-β)) (y-β)₊` -/
lemma alert_g {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    (alert hα hαβ hβ).g y = α/β * y + (β-α)/(β*(1-β)) * max 0 (y - β) := by
  have hβ0 : 0 < β := hα.trans hαβ
  have h1α : (0:ℝ) < 1 - α := by linarith
  have h1β : (0:ℝ) < 1 - β := by linarith
  set L1 := α/β * y with hL1
  set L2 := α + (1-α) * (y-β) / (1-β) with hL2
  have key1 : ∀ q, y ≤ β/α * q → L1 ≤ q := fun q hq => by
    have := mul_le_mul_of_nonneg_left hq (div_pos hα hβ0).le
    calc L1 ≤ α/β * (β/α * q) := this
      _ = q := by field_simp
  have key2 : ∀ q, y ≤ β + (1-β) * (q-α) / (1-α) → L2 ≤ q := fun q hq => by
    have h1 : (y-β)*(1-α) ≤ (1-β)*(q-α) := (le_div_iff₀ h1α).1 (by linarith)
    have h2 : (1-α) * (y-β) / (1-β) ≤ q - α := by rw [div_le_iff₀ h1β]; nlinarith
    rw [hL2]; linarith
  have hmax : (alert hα hαβ hβ).g y = max L1 L2 := by
    have hm := (alert hα hαβ hβ).g_mem hy.2
    refine le_antisymm ((alert hα hαβ hβ).g_le ⟨?_, ?_⟩ ?_) (max_le (key1 _ (hm.2.trans (min_le_left _ _)))
      (key2 _ (hm.2.trans (min_le_right _ _))))
    · exact (div_nonneg hα.le hβ0.le |> fun h => mul_nonneg h hy.1).trans (le_max_left _ _)
    · refine max_le ?_ ?_
      · rw [hL1, div_mul_eq_mul_div, div_le_one hβ0]; nlinarith [hy.2]
      · have : (1-α) * (y-β) / (1-β) ≤ 1 - α := by
          rw [div_le_iff₀ h1β]; nlinarith [hy.2]
        rw [hL2]; linarith
    · show y ≤ min (β/α * max L1 L2) (β + (1-β) * (max L1 L2 - α) / (1-α))
      apply le_min
      · calc y = β/α * L1 := by rw [hL1]; field_simp
          _ ≤ β/α * max L1 L2 := mul_le_mul_of_nonneg_left (le_max_left _ _) (div_pos hβ0 hα).le
      · calc y = β + (1-β) * (L2 - α) / (1-α) := by rw [hL2]; field_simp; ring
          _ ≤ β + (1-β) * (max L1 L2 - α) / (1-α) := by
            gcongr
            exact le_max_right _ _
  rw [hmax]
  have e2 : L2 = L1 + (β-α)/(β*(1-β)) * (y - β) := by rw [hL1, hL2]; field_simp; ring
  rw [e2, mul_max_of_nonneg _ _ (div_pos (by linarith : (0:ℝ) < β - α) (by positivity)).le, mul_zero,
    ← max_add_add_left, add_zero]

/-- two functions with the same derivative inside an interval change by the same amount -/
lemma same_change {b F D : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hb : ContinuousOn b (Icc p q))
    (hF : ContinuousOn F (Icc p q)) (hbd : ∀ n ∈ Ioo p q, HasDerivAt b (D n) n)
    (hFd : ∀ n ∈ Ioo p q, HasDerivAt F (D n) n) : b q - b p = F q - F p := by
  have hd : ∀ n ∈ Ioo p q, HasDerivAt (fun n => b n - F n) 0 n := fun n hn => by
    have := (hbd n hn).sub (hFd n hn); rw [sub_self] at this; exact this
  have hcI : ContinuousOn (fun n => b n - F n) (Icc p q) := hb.sub hF
  have hdiff : DifferentiableOn ℝ (fun n => b n - F n) (interior (Icc p q)) :=
    fun n hn => by rw [interior_Icc] at hn; exact (hd n hn).differentiableAt.differentiableWithinAt
  have up := monotoneOn_of_deriv_nonneg (convex_Icc p q) hcI hdiff (fun n hn => by
    rw [interior_Icc] at hn; exact (hd n hn).deriv.ge) (left_mem_Icc.2 hpq) (right_mem_Icc.2 hpq) hpq
  have dn := antitoneOn_of_deriv_nonpos (convex_Icc p q) hcI hdiff (fun n hn => by
    rw [interior_Icc] at hn; exact (hd n hn).deriv.le) (left_mem_Icc.2 hpq) (right_mem_Icc.2 hpq) hpq
  linarith

lemma hasDerivAt_nlog {c n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun n => n - c * Real.log n) (1 - c/n) n := by
  exact ((hasDerivAt_id' n).sub ((Real.hasDerivAt_log hn.ne').const_mul c)).congr_deriv
    (by rw [div_eq_mul_inv])

lemma continuousOn_nlog {c p q : ℝ} (hp : 0 < p) : ContinuousOn (fun n => n - c * Real.log n) (Icc p q) :=
  continuousOn_id.sub (continuousOn_const.mul (Real.continuousOn_log.mono fun n hn => (hp.trans_le hn.1).ne'))

/-- **Corollary 1 (b)**: a binary alert with `0 < α < β < 1` and `d = 1`:
`r = (α/β) ψ(φ₀) + ((β-α)/β) ψ(φ₀/(1-β))`, i.e. `φ₀` inverts this map -/
theorem alert_closed_form {φ : ℕ → ℝ → ℝ} (h : IsLaw (alert hα hαβ hβ) 0 φ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    φ 1 (α/β * psi x + (β-α)/β * psi (x/(1-β))) = x := by
  have hβ0 : 0 < β := hα.trans hαβ
  have h1β : (0:ℝ) < 1 - β := by linarith
  obtain ⟨b, b0, bc, bd, bv⟩ := budget_curve h 0 hx
  set c2 := (β-α)/β with hc2
  set z := x/(1-β) with hz
  have hz0 : 0 < z := div_pos hx h1β
  have hxz : x ≤ z := (le_div_iff₀ h1β).2 (by nlinarith)
  -- the burn rate along the curve
  have rate : ∀ n, x < n → n ≤ 1 → HasDerivAt b (α/β * (1 - x/n) + c2 * max 0 (1 - z/n)) n := by
    intro n hn hn1
    have hn0 : 0 < n := hx.trans hn
    have h1 := bd n hn
    have hy : 1 - x / n ∈ Icc (0:ℝ) 1 := ⟨by rw [sub_nonneg, div_le_one hn0]; exact hn.le,
      by have : 0 < x / n := by positivity
         linarith⟩
    rw [h.base, mul_one, max_eq_right hy.1] at h1
    have h2 : (alert hα hαβ hβ).G 0 (1 - x/n) = α/β * (1 - x/n) + c2 * max 0 (1 - z/n) := by
      unfold Roc.G; rw [alert_g hα hαβ hβ hy]
      simp only [CharP.cast_eq_zero, zero_mul, add_zero, div_one]
      congr 1
      have e1 : 1 - x/n - β = (1-β) * (1 - z/n) := by rw [hz]; field_simp; ring
      rw [e1, show max 0 ((1-β) * (1 - z/n)) = (1-β) * max 0 (1 - z/n) by
        rw [mul_max_of_nonneg _ _ h1β.le, mul_zero], hc2]
      field_simp
    rwa [h2] at h1
  have psix : psi x = 1 - x + x * Real.log x := by
    unfold psi; split_ifs with h0
    · rfl
    · have : x = 1 := le_antisymm hx1 (not_lt.1 h0)
      subst this; simp
  set F1 : ℝ → ℝ := fun n => α/β * (n - x * Real.log n) with hF1
  have F1d : ∀ n, 0 < n → HasDerivAt F1 (α/β * (1 - x/n)) n := fun n hn => (hasDerivAt_nlog hn).const_mul _
  have F1c : ∀ p q, 0 < p → ContinuousOn F1 (Icc p q) := fun p q hp => (continuousOn_nlog hp).const_smul (α/β)
  have bc' : ∀ p q, x ≤ p → ContinuousOn b (Icc p q) := fun p q hp => bc.mono fun n hn => hp.trans hn.1
  rcases le_or_gt 1 z with hz1 | hz1
  · -- the alert covers everything: only the first term
    have hch := same_change hx1 (bc' x 1 le_rfl) (F1c x 1 hx) (D := fun n => α/β * (1 - x/n))
      (fun n hn => by
        have h3 := rate n hn.1 hn.2.le
        have hn0 : 0 < n := hx.trans hn.1
        have : max 0 (1 - z/n) = 0 := max_eq_left (by rw [sub_nonpos, le_div_iff₀ hn0]; linarith [hn.2])
        rwa [this, mul_zero, add_zero] at h3)
      (fun n hn => F1d n (hx.trans hn.1))
    have hpz : psi z = 0 := by unfold psi; rw [if_neg (not_lt.2 hz1)]
    have h3 : b 1 = α/β * psi x + c2 * psi z := by
      rw [hpz, psix, b0] at *; simp only [hF1, Real.log_one, mul_zero, sub_zero] at hch; linarith
    have := (bv 1 hx1).2
    rwa [h3, div_one, one_mul] at this
  · -- below `1 - β` the defender also checks unalerted steps
    set F2 : ℝ → ℝ := fun n => F1 n + c2 * (n - z * Real.log n) with hF2
    have ch1 := same_change hxz (bc' x z le_rfl) (F1c x z hx) (D := fun n => α/β * (1 - x/n))
      (fun n hn => by
        have h3 := rate n hn.1 (hn.2.le.trans hz1.le)
        have hn0 : 0 < n := hx.trans hn.1
        have : max 0 (1 - z/n) = 0 := max_eq_left (by rw [sub_nonpos, le_div_iff₀ hn0]; linarith [hn.2])
        rwa [this, mul_zero, add_zero] at h3)
      (fun n hn => F1d n (hx.trans hn.1))
    have ch2 := same_change hz1.le (bc' z 1 hxz) ((F1c z 1 hz0).add ((continuousOn_nlog hz0).const_smul c2))
      (F := F2) (D := fun n => α/β * (1 - x/n) + c2 * (1 - z/n))
      (fun n hn => by
        have h3 := rate n (hxz.trans_lt hn.1) hn.2.le
        have hn0 : 0 < n := hz0.trans hn.1
        have : max 0 (1 - z/n) = 1 - z/n := max_eq_right (by rw [sub_nonneg, div_le_one hn0]; exact hn.1.le)
        rwa [this] at h3)
      (fun n hn => (F1d n (hz0.trans hn.1)).add ((hasDerivAt_nlog (hz0.trans hn.1)).const_mul c2))
    have hpz : psi z = 1 - z + z * Real.log z := by unfold psi; rw [if_pos hz1]
    have h3 : b 1 = α/β * psi x + c2 * psi z := by
      rw [hpz, psix]
      simp only [hF2, hF1, Real.log_one, mul_zero, sub_zero, b0] at ch1 ch2
      linear_combination ch1 + ch2
    have := (bv 1 hx1).2
    rwa [h3, div_one, one_mul] at this
end
end PacingLaw
