import PacingLaw.Law
/-! # Theorem 1 (i), (ii): the law exists, is unique, and describes the budget curves of equation (3) -/
open Set Filter Topology

namespace PacingLaw
open Roc

/-- what the construction needs from the previous level -/
structure Good (R : Roc) (e : ℕ) (φ : ℝ → ℝ) : Prop where
  zero : φ 0 = 1
  cont : ContinuousOn φ (Ici 0)
  anti : AntitoneOn φ (Ici 0)
  pos : ∀ r ∈ Ico 0 (R.rbar e), 0 < φ r
  nonneg : ∀ r, 0 ≤ r → 0 ≤ φ r
  diff : ∀ r ∈ Ioo 0 (R.rbar e), DifferentiableAt ℝ φ r

lemma Good.one (R : Roc) (e : ℕ) : Good R e (fun _ => 1) :=
  ⟨rfl, continuousOn_const, fun _ _ _ _ _ => le_rfl, fun _ _ => one_pos, fun _ _ => zero_le_one,
    fun _ _ => differentiableAt_const _⟩

lemma Step.good {R : Roc} {e : ℕ} {φ ψ : ℝ → ℝ} (h : Step R e φ ψ) : Good R e ψ :=
  ⟨h.zero, h.cont, h.anti, h.pos, fun r hr => by
    rcases lt_or_ge r (R.rbar e) with h1 | h1
    · exact (h.pos r ⟨hr, h1⟩).le
    · exact (h.vanish r h1).ge, fun r hr => (h.ode r hr).differentiableAt⟩

/-- just left of a point with positive derivative a function is smaller -/
lemma eventually_lt_left {J : ℝ → ℝ} {p t : ℝ} (h : HasDerivAt J p t) (hp : 0 < p) :
    ∀ᶠ s in 𝓝[<] t, J s < J t := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono t (fun s hs => ne_of_lt (mem_Iio.1 hs) : Iio t ⊆ {t}ᶜ))
  filter_upwards [h1.eventually_const_lt hp, self_mem_nhdsWithin] with s hs hst
  have hst' : s < t := hst
  rw [slope_def_field] at hs
  have := (div_pos_iff.1 hs).resolve_left (fun h => by linarith [h.2])
  linarith [this.1]

/-- the right side of (3) for `v = 1`, extended to all arguments -/
noncomputable def rhs (R : Roc) (e : ℕ) (φ : ℝ → ℝ) (t y : ℝ) : ℝ :=
  R.G e (1 - 1 / max 1 (max 1 t * φ (max 0 y / max 1 t)))

section
variable {R : Roc} {e : ℕ} {φ : ℝ → ℝ}

lemma arg_le (x : ℝ) : 1 - 1 / max 1 x ≤ 1 := by
  have : 0 ≤ 1 / max 1 x := by positivity
  linarith

lemma arg_nonneg (x : ℝ) : 0 ≤ 1 - 1 / max 1 x := by
  have := (div_le_one (lt_of_lt_of_le one_pos (le_max_left 1 x))).2 (le_max_left 1 x)
  linarith

lemma rhs_nonneg (t y : ℝ) : 0 ≤ rhs R e φ t y := G_nonneg (arg_le _)
lemma rhs_le_rbar (t y : ℝ) : rhs R e φ t y ≤ R.rbar e := G_le_rbar (arg_le _)

lemma rhs_mono {x y : ℝ} (h : x ≤ y) : R.G e (1 - 1 / max 1 x) ≤ R.G e (1 - 1 / max 1 y) := by
  refine G_mono ?_ (arg_le _)
  have := one_div_le_one_div_of_le (lt_of_lt_of_le one_pos (le_max_left 1 x)) (max_le_max (le_refl 1) h)
  linarith

lemma rhs_anti (hφ : Good R e φ) (t : ℝ) : Antitone (rhs R e φ t) := by
  intro x y hxy
  have ht : 0 < max 1 t := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine rhs_mono (mul_le_mul_of_nonneg_left (hφ.anti ?_ ?_ ?_) ht.le)
  · exact div_nonneg (le_max_left _ _) ht.le
  · exact div_nonneg (le_max_left _ _) ht.le
  · exact div_le_div_of_nonneg_right (max_le_max le_rfl hxy) ht.le

lemma rhs_cont (hφ : Good R e φ) : Continuous (Function.uncurry (rhs R e φ)) := by
  have ht : ∀ t : ℝ, 0 < max 1 t := fun t => lt_of_lt_of_le one_pos (le_max_left _ _)
  have c1 : Continuous fun p : ℝ × ℝ => φ (max 0 p.2 / max 1 p.1) :=
    hφ.cont.comp_continuous ((by fun_prop : Continuous fun p : ℝ × ℝ => max 0 p.2).div
      (by fun_prop) fun p => (ht p.1).ne') fun p => div_nonneg (le_max_left _ _) (ht _).le
  have c2 : Continuous fun p : ℝ × ℝ => 1 - 1 / max 1 (max 1 p.1 * φ (max 0 p.2 / max 1 p.1)) :=
    have c3 : Continuous fun p : ℝ × ℝ => max 1 (max 1 p.1 * φ (max 0 p.2 / max 1 p.1)) :=
      (continuous_const (y := (1:ℝ))).max (((continuous_const (y := (1:ℝ))).max continuous_fst).mul c1)
    continuous_const.sub ((continuous_const (y := (1:ℝ))).div c3 fun p => (ht _).ne')
  exact G_continuousOn.comp_continuous c2 fun p => arg_le _

lemma rhs_eq {t y : ℝ} (ht : 1 ≤ t) (hy : 0 ≤ y) :
    rhs R e φ t y = R.G e (1 - 1 / max 1 (t * φ (y / t))) := by
  unfold rhs; rw [max_eq_right ht, max_eq_right hy]

/-- The budget curve for `v = 1` and everything we need about it: `β` solves (3), and `σ = β(t)/t`
increases strictly from `0` to `r̄`. -/
lemma curve (hφ : Good R e φ) : ∃ β : ℝ → ℝ, β 1 = 0 ∧ ContinuousOn β (Ici 1) ∧ (∀ t, 1 ≤ t → 0 ≤ β t) ∧
    (∀ t, 1 < t → 1 < t * φ (β t / t)) ∧
    (∀ t, 1 < t → HasDerivAt β (R.G e (1 - 1 / (t * φ (β t / t)))) t) ∧
    (∀ t, 1 < t → β t / t < R.G e (1 - 1 / (t * φ (β t / t)))) ∧
    (∀ t, 1 ≤ t → β t / t < R.rbar e) ∧ (∀ r, r < R.rbar e → ∃ t, 1 ≤ t ∧ r < β t / t) := by
  obtain ⟨β, h1, hc, hd⟩ := exists_solution (F := rhs R e φ) (rhs_cont hφ) rhs_nonneg
    (fun t y => (rhs_le_rbar t y).trans rbar_le_one) (rhs_anti hφ) 1
  have hmono : MonotoneOn β (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hc ?_ ?_ <;>
    · intro t ht; rw [interior_Ici] at ht
      first | exact (hd t ht).differentiableAt.differentiableWithinAt
            | (rw [(hd t ht).deriv]; exact rhs_nonneg _ _)
  have h0 : ∀ t, 1 ≤ t → 0 ≤ β t := fun t ht => by
    rw [← h1]; exact hmono (mem_Ici.2 le_rfl) ht ht
  have hd' : ∀ t, 1 < t → HasDerivAt β (R.G e (1 - 1 / max 1 (t * φ (β t / t)))) t := fun t ht => by
    have := hd t ht; rwa [rhs_eq ht.le (h0 t ht.le)] at this
  have hlip : ∀ s t, 1 ≤ s → s ≤ t → β t - β s ≤ R.rbar e * (t - s) := by
    intro s t hs hst
    refine (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le (hc.mono fun x hx => hs.trans hx.1) ?_ ?_ s
      (left_mem_Icc.2 hst) t (right_mem_Icc.2 hst) hst <;>
    · intro x hx; rw [interior_Icc] at hx
      have hx' := hs.trans_lt hx.1
      first | exact (hd' x hx').differentiableAt.differentiableWithinAt
            | (rw [(hd' x hx').deriv]; exact G_le_rbar (arg_le _))
  have hup : ∀ t, 1 ≤ t → β t / t < R.rbar e := fun t ht => by
    have := hlip 1 t le_rfl ht
    have := rbar_pos (R := R) (e := e)
    rw [div_lt_iff₀ (by linarith)]; rw [h1] at *; nlinarith
  -- scaling: `β(t)/t` is monotone
  have hσmono : ∀ s t, 1 ≤ s → s ≤ t → β s / s ≤ β t / t := by
    intro s t hs hst
    have hs0 : 0 < s := by linarith
    set c := t / s with hcd
    have hc1 : 1 ≤ c := (one_le_div hs0).2 hst
    have hc0 : 0 < c := by linarith
    have hD := stays_nonpos (D := fun x => β x - β (c*x) / c)
      (D' := fun x => R.G e (1 - 1 / max 1 (x * φ (β x / x))) -
        R.G e (1 - 1 / max 1 (c*x * φ (β (c*x) / (c*x))))) hs
      ((hc.mono Icc_subset_Ici_self).sub ((hc.comp (by fun_prop) (fun x (hx : x ∈ Icc 1 s) => by
        have := hx.1; change 1 ≤ c*x; nlinarith)).div_const c))
      (by simp only [h1, mul_one, zero_sub]; exact neg_nonpos.2 (div_nonneg (h0 c hc1) hc0.le))
      (fun x hx hpos => ?_)
    · have hcs : c * s = t := by rw [hcd, div_mul_cancel₀ _ hs0.ne']
      simp only [hcs] at hD
      rw [div_le_div_iff₀ hs0 (by linarith)]
      have : β s ≤ β t / c := by linarith
      rw [le_div_iff₀ hc0, hcd, mul_div_assoc', div_le_iff₀ hs0] at this; linarith
    · have hx0 : 0 < x := by linarith [hx.1]
      have hcx : 1 < c * x := by nlinarith [hx.1]
      refine ⟨?_, sub_nonpos.2 (rhs_mono ?_)⟩
      · have h2 := ((hd' (c*x) hcx).scomp x ((hasDerivAt_id x).const_mul c)).div_const c
        have h3 := (hd' x hx.1).sub h2
        refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
        · simp [Function.comp]
        · simp only [smul_eq_mul, mul_one]; rw [mul_div_cancel_left₀ _ hc0.ne']
      · have hle : β (c*x) / (c*x) ≤ β x / x := by
          rw [← div_div]; exact div_le_div_of_nonneg_right (by linarith) hx0.le
        have h4 := hφ.anti (div_nonneg (h0 _ hcx.le) (by linarith : (0:ℝ) ≤ c*x))
          (div_nonneg (h0 x hx.1.le) hx0.le) hle
        have h5 := hφ.nonneg _ (div_nonneg (h0 _ hcx.le) (by linarith : (0:ℝ) ≤ c*x))
        have h6 := mul_le_mul_of_nonneg_left h4 hx0.le
        nlinarith [mul_nonneg hx0.le h5]
  have hσd : ∀ t, 1 < t → HasDerivAt (fun t => β t / t)
      ((R.G e (1 - 1 / max 1 (t * φ (β t / t))) - β t / t) / t) t := fun t ht => by
    have ht0 : 0 < t := by linarith
    refine ((hd' t ht).fun_div (hasDerivAt_id t) ht0.ne').congr_deriv ?_
    simp only [id]; field_simp
  have hH0 : ∀ t, 1 < t → 0 ≤ R.G e (1 - 1 / max 1 (t * φ (β t / t))) - β t / t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    by_contra hneg; push Not at hneg
    have h2 := eventually_lt_left (hσd t ht).neg (neg_pos.2 (div_neg_of_neg_of_pos hneg ht0))
    obtain ⟨s, hs, hs'⟩ := (h2.and (Ioo_mem_nhdsLT ht)).exists
    have := hσmono s t hs'.1.le hs'.2.le
    simp only [Pi.neg_apply] at hs; linarith
  have hσpos : ∀ t, 1 < t → 0 < β t / t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    refine div_pos (lt_of_le_of_ne (h0 t ht.le) fun h => ?_) ht0
    set s := (1+t)/2 with hsd
    have hs : s ∈ Ioo 1 t := ⟨by rw [hsd]; linarith, by rw [hsd]; linarith⟩
    have hz : ∀ x ∈ Icc 1 t, β x = 0 := fun x hx =>
      le_antisymm (by rw [h]; exact hmono hx.1 ht.le hx.2) (h0 x hx.1)
    have hd0 : HasDerivAt β 0 s := (hasDerivAt_const s 0).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx using hz x ⟨hx.1.le, hx.2.le⟩)
    have := hd0.unique (hd' s hs.1)
    rw [hz s ⟨hs.1.le, hs.2.le⟩, zero_div, hφ.zero, mul_one, max_eq_right hs.1.le] at this
    have h3 := G_strict (R := R) (e := e) le_rfl
      (by rw [sub_pos]; exact (div_lt_one (by linarith [hs.1])).2 hs.1 : 0 < 1 - 1/s)
      (by have : 0 < 1/s := by have := hs.1; positivity
          linarith)
    rw [G_zero] at h3; linarith
  have hW : ∀ t, 1 < t → 1 < t * φ (β t / t) := by
    intro t ht
    by_contra hcon; push Not at hcon
    have := hH0 t ht
    rw [max_eq_left hcon, div_one, sub_self, G_zero] at this
    linarith [hσpos t ht]
  have hH : ∀ t, 1 < t → 0 < R.G e (1 - 1 / max 1 (t * φ (β t / t))) - β t / t := by
    intro t ht
    refine lt_of_le_of_ne (hH0 t ht) fun heq => ?_
    have ht0 : 0 < t := by linarith
    have hx0 : β t / t ∈ Ioo 0 (R.rbar e) := ⟨hσpos t ht, hup t ht.le⟩
    have hσ' := hσd t ht
    rw [← heq, zero_div] at hσ'
    have hφ' := (hφ.diff _ hx0).hasDerivAt
    have hWd : HasDerivAt (fun s => s * φ (β s / s)) (φ (β t / t)) t := by
      have h2 : HasDerivAt (fun s => φ (β s / s)) (deriv φ (β t / t) * 0) t :=
        HasDerivAt.comp (h := fun s => β s / s) t hφ' hσ'
      refine ((hasDerivAt_id t).fun_mul h2).congr_deriv ?_
      simp
    have hWt := hW t ht
    have hφp := hφ.pos _ ⟨hx0.1.le, hx0.2⟩
    have hud : HasDerivAt (fun s => 1 - 1 / (s * φ (β s / s))) (φ (β t / t) / (t * φ (β t / t))^2) t := by
      have hne : t * φ (β t / t) ≠ 0 := by linarith
      refine (((hasDerivAt_const t (1:ℝ)).fun_div hWd hne).const_sub 1).congr_deriv ?_
      ring
    have hcp : 0 < φ (β t / t) / (t * φ (β t / t))^2 := by positivity
    have hκ : 0 < R.κ / (1+e)^2 := by have := R.κ_pos; positivity
    have hJ : HasDerivAt (fun s => R.κ / (1+e)^2 * (1 - 1 / (s * φ (β s / s))) - β s / s)
        (R.κ / (1+e)^2 * (φ (β t / t) / (t * φ (β t / t))^2)) t := by
      simpa using (hud.const_mul (R.κ / (1+e)^2)).fun_sub hσ'
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := (((eventually_lt_left hud hcp).and
      (eventually_lt_left hJ (mul_pos hκ hcp))).and (Ioo_mem_nhdsLT ht)).exists
    have hWs := hW s hs3.1
    have g1 := G_slope (R := R) (e := e) (y := 1 - 1 / (s * φ (β s / s))) (z := 1 - 1 / (t * φ (β t / t)))
      (by rw [sub_nonneg]; exact (div_le_one (by linarith)).2 hWs.le) hs1.le
      (by have : 0 < 1 / (t * φ (β t / t)) := by positivity
          linarith)
    have g2 := hH0 s hs3.1
    rw [max_eq_right hWs.le] at g2
    rw [max_eq_right hWt.le] at heq
    linarith
  refine ⟨β, h1, hc, h0, hW, fun t ht => ?_, fun t ht => ?_, hup, ?_⟩
  · have := hd' t ht; rwa [max_eq_right (hW t ht).le] at this
  · have := hH t ht; rw [max_eq_right (hW t ht).le] at this; linarith
  · -- the curve reaches every rate below `r̄`
    intro r hr
    by_contra hcon; push Not at hcon
    have hrb := rbar_pos (R := R) (e := e)
    have hr0 : 0 ≤ r := by have := hcon 1 le_rfl; rwa [h1, zero_div] at this
    have hφr := hφ.pos r ⟨hr0, hr⟩
    set M := (r + R.rbar e)/2 with hM
    have hG1 : ContinuousWithinAt (R.G e) (Iic 1) 1 := G_continuousOn 1 (mem_Iic.2 le_rfl)
    obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousWithinAt_iff.1 hG1 ((R.rbar e - r)/2) (by linarith)
    set t1 := max 1 (2/(δ * φ r)) with ht1
    have ht1' : 1 ≤ t1 := le_max_left _ _
    have hburn : ∀ x, t1 < x → M ≤ R.G e (1 - 1 / max 1 (x * φ (β x / x))) := by
      intro x hx
      have hx1 : 1 < x := ht1'.trans_lt hx
      rw [max_eq_right (hW x hx1).le]
      have h2 : φ r ≤ φ (β x / x) := hφ.anti (hσpos x hx1).le hr0 (hcon x hx1.le)
      have h3 : 2/δ ≤ x * φ (β x / x) := by
        have h4 : 2/(δ * φ r) < x := (le_max_right _ _).trans_lt hx
        rw [div_lt_iff₀ (by positivity)] at h4
        rw [div_le_iff₀ hδ]
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ x*δ)]
      have h5 : 1 / (x * φ (β x / x)) ≤ δ/2 := by
        have := one_div_le_one_div_of_le (by positivity) h3
        rwa [one_div_div] at this
      have h6 : 0 < 1 / (x * φ (β x / x)) := by have := hW x hx1; positivity
      have h7 := hGδ (x := 1 - 1 / (x * φ (β x / x))) (by simp only [mem_Iic]; linarith)
        (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
      rw [Real.dist_eq, abs_sub_lt_iff] at h7
      have : R.G e 1 = R.rbar e := rfl
      rw [hM]; linarith [h7.2]
    set t := t1 * (2 * M) / (M - r) + t1 with ht
    have hMr : 0 < M - r := by rw [hM]; linarith
    have hM0 : 0 < M := by linarith
    have htt : t1 < t := by have : 0 < t1 * (2 * M) / (M - r) := by positivity
                            linarith
    have hgrow := (convex_Icc t1 t).mul_sub_le_image_sub_of_le_deriv (f := β) (C := M)
      (hc.mono fun x hx => ht1'.trans hx.1)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hd' x (ht1'.trans_lt hx.1)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hd' x (ht1'.trans_lt hx.1)).deriv]; exact hburn x hx.1)
      t1 (left_mem_Icc.2 htt.le) t (right_mem_Icc.2 htt.le) htt.le
    have hfin := hcon t (ht1'.trans htt.le)
    rw [div_le_iff₀ (by linarith)] at hfin
    have hb1 := h0 t1 ht1'
    have key : (M - r) * t = t1 * (2 * M) + (M - r) * t1 := by rw [ht]; field_simp
    nlinarith

/-- **Theorem 1 (i), (ii)**, one level: from any admissible `φ` the next law exists, and for every `v > 0`
the budget curve `b(·; v)` that solves (3) satisfies `n ψ(b(n)/n) = v`. -/
theorem exists_step (hφ : Good R e φ) : ∃ ψ : ℝ → ℝ, Step R e φ ψ ∧
    ∀ v : ℝ, 0 < v → ∃ b : ℝ → ℝ, b v = 0 ∧ ContinuousOn b (Ici v) ∧
      (∀ n, v < n → HasDerivAt b (R.G e (max 0 (1 - v / (n * φ (b n / n))))) n) ∧
      ∀ n, v ≤ n → 0 ≤ b n ∧ n * ψ (b n / n) = v := by
  obtain ⟨β, h1, hc, h0, hW, hd, hH, hup, hreach⟩ := curve hφ
  set σ : ℝ → ℝ := fun t => β t / t with hσ
  have hσc : ContinuousOn σ (Ici 1) := hc.div continuousOn_id fun t ht => by
    have : (1:ℝ) ≤ t := ht
    exact (by linarith : (0:ℝ) < t).ne'
  have hσd : ∀ t, 1 < t → HasDerivAt σ ((R.G e (1 - 1 / (t * φ (σ t))) - σ t) / t) t := fun t ht => by
    have ht0 : 0 < t := by linarith
    refine ((hd t ht).fun_div (hasDerivAt_id t) ht0.ne').congr_deriv ?_
    change _ = (R.G e (1 - 1 / (t * φ (β t / t))) - β t / t) / t
    rw [id_eq]
    field_simp
  have hσs : StrictMonoOn σ (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) hσc fun t ht => ?_
    rw [interior_Ici] at ht
    have ht' : 1 < t := ht
    rw [(hσd t ht').deriv]; exact div_pos (sub_pos.2 (hH t ht')) (by linarith)
  have hσ1 : σ 1 = 0 := by simp [hσ, h1]
  have hσ0 : ∀ t, 1 ≤ t → 0 ≤ σ t := fun t ht => div_nonneg (h0 t ht) (by linarith)
  have hsurj : ∀ r ∈ Ico 0 (R.rbar e), ∃ t, 1 ≤ t ∧ σ t = r := by
    intro r hr
    obtain ⟨T, hT, hrT⟩ := hreach r hr.2
    obtain ⟨t, ht, e1⟩ := intermediate_value_Icc hT (hσc.mono Icc_subset_Ici_self)
      ⟨by rw [hσ1]; exact hr.1, hrT.le⟩
    exact ⟨t, ht.1, e1⟩
  choose! τ hτ1 hτ using hsurj
  have hτσ : ∀ t, 1 ≤ t → τ (σ t) = t := fun t ht =>
    hσs.injOn (hτ1 _ ⟨hσ0 t ht, hup t ht⟩) ht (hτ _ ⟨hσ0 t ht, hup t ht⟩)
  have hτm : ∀ x ∈ Ico 0 (R.rbar e), ∀ y ∈ Ico 0 (R.rbar e), x ≤ y → τ x ≤ τ y := fun x hx y hy hxy => by
    by_contra hcon; push Not at hcon
    have := hσs (hτ1 y hy) (hτ1 x hx) hcon
    rw [hτ x hx, hτ y hy] at this; linarith
  classical
  set ψ : ℝ → ℝ := fun r => if r ∈ Ico 0 (R.rbar e) then 1 / τ r else 0 with hψ
  have hψin : ∀ r ∈ Ico 0 (R.rbar e), ψ r = 1 / τ r := fun r hr => by simp only [hψ]; exact ite_eq_left hr
  have hψout : ∀ r, r ∉ Ico 0 (R.rbar e) → ψ r = 0 := fun r hr => by simp only [hψ]; exact ite_eq_right hr
  have hψσ : ∀ t, 1 ≤ t → ψ (σ t) = 1 / t := fun t ht => by
    rw [hψin _ ⟨hσ0 t ht, hup t ht⟩, hτσ t ht]
  have hψpos : ∀ r ∈ Ico 0 (R.rbar e), 0 < ψ r := fun r hr => by
    rw [hψin r hr]; have := hτ1 r hr; positivity
  have hψv : ∀ r, R.rbar e ≤ r → ψ r = 0 := fun r hr => by
    exact hψout r fun h => absurd h.2 (not_lt.2 hr)
  have hψnn : ∀ r, 0 ≤ ψ r := fun r => by
    by_cases h : r ∈ Ico 0 (R.rbar e)
    · exact (hψpos r h).le
    · rw [hψout r h]
  have hψ0 : ψ 0 = 1 := by have := hψσ 1 le_rfl; rwa [hσ1, div_one] at this
  have hψa : AntitoneOn ψ (Ici 0) := by
    intro x hx y hy hxy
    rcases lt_or_ge y (R.rbar e) with h | h
    · have hx' : x ∈ Ico 0 (R.rbar e) := ⟨hx, hxy.trans_lt h⟩
      have hy' : y ∈ Ico 0 (R.rbar e) := ⟨hy, h⟩
      rw [hψin x hx', hψin y hy']
      exact one_div_le_one_div_of_le (by linarith [hτ1 x hx']) (hτm x hx' y hy' hxy)
    · rw [hψv y h]; exact hψnn x
  have hode : ∀ r ∈ Ioo 0 (R.rbar e), r < R.G e (1 - ψ r / φ r) ∧
      HasDerivAt ψ (-ψ r / (R.G e (1 - ψ r / φ r) - r)) r := by
    intro r hr
    have hr' : r ∈ Ico 0 (R.rbar e) := ⟨hr.1.le, hr.2⟩
    have ht1 : 1 < τ r := lt_of_le_of_ne (hτ1 r hr') fun h => by
      have := hτ r hr'; rw [← h, hσ1] at this; linarith [hr.1]
    have hσr := hτ r hr'
    have e1 : 1 / (τ r * φ (σ (τ r))) = ψ r / φ r := by
      rw [hσr, hψin r hr', div_div]
    have hb := hH (τ r) ht1
    change σ (τ r) < R.G e (1 - 1 / (τ r * φ (σ (τ r)))) at hb
    rw [e1, hσr] at hb
    refine ⟨hb, ?_⟩
    have hσ' := hσd (τ r) ht1
    rw [e1, hσr] at hσ'
    have ht0 : 0 < τ r := by linarith
    have hDpos := sub_pos.2 hb
    have hτc : ContinuousAt τ r := by
      refine continuousAt_of_monotoneOn_of_image_mem_nhds (s := Ioo 0 (R.rbar e))
        (fun x hx y hy hxy => hτm x ⟨hx.1.le, hx.2⟩ y ⟨hy.1.le, hy.2⟩ hxy) (Ioo_mem_nhds hr.1 hr.2) ?_
      refine mem_of_superset (Ioi_mem_nhds ht1) fun t ht => ?_
      have ht' : 1 < t := ht
      exact ⟨σ t, ⟨by rw [← hσ1]; exact hσs (mem_Ici.2 le_rfl) ht'.le ht', hup t ht'.le⟩, hτσ t ht'.le⟩
    have hτd := hσ'.of_local_left_inverse hτc (div_pos hDpos ht0).ne' (by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy using hτ y ⟨hy.1.le, hy.2⟩)
    have h2 := (hasDerivAt_const r (1:ℝ)).fun_div hτd ht0.ne'
    have hψr : ψ r = 1 / τ r := hψin r hr'
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
      exact hψin y ⟨hy.1.le, hy.2⟩
    · rw [hψr]
      generalize R.G e (1 - 1 / τ r / φ r) - r = D at *
      by_cases hD0 : D = 0
      · simp [hD0]
      · field_simp; ring
  have hstep : Step R e φ ψ := by
    refine ⟨hψ0, ?_, hψa, hψpos, hψv, ?_, fun r hr => (hode r hr).1, fun r hr => (hode r hr).2⟩
    · intro r hr
      have hr0 : 0 ≤ r := hr
      have hbpos := rbar_pos (R := R) (e := e)
      rcases hr0.eq_or_lt with h2 | h2
      · subst h2
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have ht : (1:ℝ) < 1 + ε := by linarith
        have hp : 0 < σ (1+ε) := by rw [← hσ1]; exact hσs (mem_Ici.2 le_rfl) ht.le ht
        refine ⟨σ (1+ε), hp, fun {x} hx hxd => ?_⟩
        have hx0 : 0 ≤ x := hx
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0] at hxd
        have a1 := hψa hx0 hp.le hxd.le
        have a2 := hψa (mem_Ici.2 le_rfl) hx0 hx0
        rw [hψσ _ ht.le] at a1
        rw [hψ0] at a2 ⊢
        have a3 : 1 - ε < 1/(1+ε) := by rw [lt_div_iff₀ (by linarith)]; nlinarith
        rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
      · rcases lt_or_ge r (R.rbar e) with h3 | h3
        · exact (hode r ⟨h2, h3⟩).2.continuousAt.continuousWithinAt
        · rw [Metric.continuousWithinAt_iff]
          intro ε hε
          have ht : (1:ℝ) ≤ 1 + 1/ε := by have : 0 < 1/ε := by positivity
                                          linarith
          have hlt : σ (1 + 1/ε) < r := (hup _ ht).trans_le h3
          refine ⟨r - σ (1 + 1/ε), sub_pos.2 hlt, fun {x} hx hxd => ?_⟩
          rw [Real.dist_eq, abs_sub_lt_iff] at hxd
          have a1 := hψa (hσ0 _ ht) hx (by linarith)
          rw [hψσ _ ht] at a1
          have a2 : 1/(1+1/ε) < ε := by
            rw [div_lt_iff₀ (by linarith)]
            have : ε * (1 + 1/ε) = ε + 1 := by field_simp
            linarith
          rw [hψv r h3, Real.dist_eq, sub_zero, abs_of_nonneg (hψnn x)]; linarith
    · intro r hr
      rcases lt_or_ge r (R.rbar e) with h | h
      · have hr' : r ∈ Ico 0 (R.rbar e) := ⟨hr, h⟩
        rcases (hτ1 r hr').eq_or_lt with h2 | h2
        · have h3 := hτ r hr'
          rw [← h2, hσ1] at h3
          rw [← h3, hψ0, hφ.zero]
        · have h3 := hW _ h2
          change 1 < τ r * φ (σ (τ r)) at h3
          rw [hτ r hr'] at h3
          rw [hψin r hr', div_le_iff₀ (by linarith)]; linarith
      · rw [hψv r h]; exact hφ.nonneg r hr
  refine ⟨ψ, hstep, fun v hv => ⟨fun n => v * β (n / v), by simp [hv.ne', h1], ?_, fun n hn => ?_, fun n hn => ?_⟩⟩
  · refine continuousOn_const.mul (hc.comp (by fun_prop) fun n hn => ?_)
    exact (one_le_div hv).2 hn
  · have hn1 : 1 < n / v := (one_lt_div hv).2 hn
    have hn0 : 0 < n := hv.trans hn
    have h2 := ((hd (n/v) hn1).scomp n ((hasDerivAt_id n).div_const v)).const_mul v
    refine h2.congr_deriv ?_
    have e1 : v * β (n/v) / n = β (n/v) / (n/v) := by field_simp
    have e2 : v / (n * φ (β (n/v) / (n/v))) = 1 / (n/v * φ (β (n/v) / (n/v))) := by
      have := hW _ hn1
      field_simp
    have hW' := hW _ hn1
    rw [e1, e2, max_eq_right]
    · simp only [smul_eq_mul]; field_simp
    · rw [sub_nonneg]; exact (div_le_one (by linarith)).2 hW'.le
  · have hn1 : 1 ≤ n / v := (one_le_div hv).2 hn
    have hn0 : 0 < n := hv.trans_le hn
    have e1 : v * β (n/v) / n = σ (n/v) := by simp only [hσ]; field_simp
    refine ⟨mul_nonneg hv.le (h0 _ hn1), ?_⟩
    simp only []
    rw [e1, hψσ _ hn1]; field_simp

/-- one level is unique -/
theorem step_unique (hφ : Good R e φ) {ψ χ : ℝ → ℝ} (h1 : Step R e φ ψ) (h2 : Step R e φ χ) :
    ∀ r, 0 ≤ r → ψ r = χ r := by
  have key : ∀ {ψ χ : ℝ → ℝ}, Step R e φ ψ → Step R e φ χ → ∀ r ∈ Ico 0 (R.rbar e), ψ r ≤ χ r := by
    intro ψ χ h1 h2 r hr
    have := stays_nonpos (D := fun x => ψ x - χ x)
      (D' := fun x => -ψ x / (R.G e (1 - ψ x / φ x) - x) - -χ x / (R.G e (1 - χ x / φ x) - x)) hr.1
      ((h1.cont.sub h2.cont).mono Icc_subset_Ici_self) (by simp [h1.zero, h2.zero]) (fun x hx hpos => ?_)
    · linarith
    · have hx' : x ∈ Ioo 0 (R.rbar e) := ⟨hx.1, hx.2.trans hr.2⟩
      have hx'' : x ∈ Ico 0 (R.rbar e) := ⟨hx.1.le, hx'.2⟩
      refine ⟨(h1.ode x hx').sub (h2.ode x hx'), ?_⟩
      have p := hφ.pos x hx''
      have b1 := sub_pos.2 (h1.burn x hx')
      have b2 := sub_pos.2 (h2.burn x hx')
      have c1 := div_le_div_of_nonneg_right (by linarith : χ x ≤ ψ x) p.le
      have c2 : R.G e (1 - ψ x / φ x) ≤ R.G e (1 - χ x / φ x) :=
        G_mono (by linarith) (by have := div_pos (h2.pos x hx'') p; linarith)
      have := div_le_div₀ (h1.pos x hx'').le (by linarith : χ x ≤ ψ x) b1 (by linarith :
        R.G e (1 - ψ x / φ x) - x ≤ R.G e (1 - χ x / φ x) - x)
      rw [neg_div, neg_div]; linarith
  intro r hr
  rcases lt_or_ge r (R.rbar e) with h | h
  · exact le_antisymm (key h1 h2 r ⟨hr, h⟩) (key h2 h1 r ⟨hr, h⟩)
  · rw [h1.vanish r h, h2.vanish r h]
end

/-- **Theorem 1**: the law exists for every detector and protection radius -/
theorem exists_law (R : Roc) (e : ℕ) : ∃ φ, IsLaw R e φ := by
  choose! next hnext _ using fun φ (h : Good R e φ) => exists_step h
  let φ : ℕ → ℝ → ℝ := fun k => Nat.rec (fun _ => 1) (fun _ φ => next φ) k
  have hg : ∀ k, Good R e (φ k) := by
    intro k
    induction k with
    | zero => exact Good.one R e
    | succ k ih => exact (hnext _ ih).good
  exact ⟨φ, rfl, fun k => hnext _ (hg k)⟩

lemma IsLaw.good {R : Roc} {e : ℕ} {φ : ℕ → ℝ → ℝ} (h : IsLaw R e φ) : ∀ k, Good R e (φ k)
  | 0 => by rw [h.base]; exact Good.one R e
  | k+1 => (h.step k).good
end PacingLaw
