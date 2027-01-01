import Mathlib
/-! # Scalar ODEs with a continuous right side that decreases in the state
Existence (Mathlib has Picard–Lindelöf but not Peano) by averaging the right side, and uniqueness. -/
open Set Filter Topology

namespace PacingLaw

/-- a function that starts `≤ 0` and does not increase while positive stays `≤ 0` -/
lemma stays_nonpos {D D' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn D (Icc a b)) (h0 : D a ≤ 0)
    (hd : ∀ t ∈ Ioo a b, 0 < D t → HasDerivAt D (D' t) t ∧ D' t ≤ 0) : D b ≤ 0 := by
  by_contra hcon
  push Not at hcon
  set S := {t ∈ Icc a b | D t ≤ 0} with hS
  have hScl : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨a, left_mem_Icc.2 hab, h0⟩
  have hSb : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  have hs := hScl.csSup_mem hSne hSb
  set s := sSup S
  have hsb : s < b := lt_of_le_of_ne hs.1.2 fun h => by have := hs.2; rw [h] at this; linarith
  have hpos : ∀ t ∈ Ioo s b, 0 < D t := fun t ht => by
    by_contra h; push Not at h
    exact absurd (le_csSup hSb ⟨⟨hs.1.1.trans ht.1.le, ht.2.le⟩, h⟩) (not_le.2 ht.1)
  have hanti : AntitoneOn D (Icc s b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s b) (hc.mono (Icc_subset_Icc_left hs.1.1)) ?_ ?_ <;>
    · intro t ht; rw [interior_Icc] at ht
      have := hd t ⟨lt_of_le_of_lt hs.1.1 ht.1, ht.2⟩ (hpos t ht)
      first | exact this.1.differentiableAt.differentiableWithinAt | (rw [this.1.deriv]; exact this.2)
  have := hanti (left_mem_Icc.2 hsb.le) (right_mem_Icc.2 hsb.le) hsb.le
  linarith [hs.2]

section
variable {F : ℝ → ℝ → ℝ}

/-- uniqueness, and comparison with different starting values -/
lemma ode_le (ha : ∀ t, Antitone (F t)) {a b : ℝ} (hab : a ≤ b) {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hw : ContinuousOn w (Icc a b)) (h0 : u a ≤ w a)
    (du : ∀ t ∈ Ioo a b, HasDerivAt u (F t (u t)) t) (dw : ∀ t ∈ Ioo a b, HasDerivAt w (F t (w t)) t) :
    u b ≤ w b := by
  have := stays_nonpos (D := fun t => u t - w t) (D' := fun t => F t (u t) - F t (w t)) hab (hu.sub hw)
    (by linarith) (fun t ht hpos => ⟨(du t ht).sub (dw t ht), sub_nonpos.2 (ha t (by linarith))⟩)
  linarith

/-- average of the right side over `[y, y + 1/(n+1)]` -/
noncomputable def avg (F : ℝ → ℝ → ℝ) (n : ℕ) (t y : ℝ) : ℝ := (n+1) * ∫ s in y..(y + 1/(n+1)), F t s

lemma avg_bounds (hc : Continuous (Function.uncurry F)) (ha : ∀ t, Antitone (F t)) (n : ℕ) (t y : ℝ) :
    F t (y + 1/(n+1)) ≤ avg F n t y ∧ avg F n t y ≤ F t y := by
  have hn : (0:ℝ) < n + 1 := by positivity
  have hle : y ≤ y + 1/(n+1) := by have : 0 < 1/((n:ℝ)+1) := by positivity
                                   linarith
  have hFt : Continuous (F t) := hc.comp (by fun_prop : Continuous fun s => (t, s))
  have hi : IntervalIntegrable (F t) MeasureTheory.volume y (y + 1/(n+1)) := hFt.intervalIntegrable _ _
  have l := intervalIntegral.integral_mono_on hle (g := F t) (f := fun _ => F t (y + 1/(n+1)))
    (by simp) hi (fun s hs => ha t hs.2)
  have u := intervalIntegral.integral_mono_on hle (f := F t) (g := fun _ => F t y)
    hi (by simp) (fun s hs => ha t hs.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at l u
  unfold avg
  constructor
  · have := mul_le_mul_of_nonneg_left l hn.le
    rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at this
  · have := mul_le_mul_of_nonneg_left u hn.le
    rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at this

lemma avg_solution (hc : Continuous (Function.uncurry F)) (h0 : ∀ t y, 0 ≤ F t y) (h1 : ∀ t y, F t y ≤ 1)
    (ha : ∀ t, Antitone (F t)) {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∃ u : ℝ → ℝ, u a = 0 ∧ ∀ t ∈ Icc a b, HasDerivWithinAt u (avg F n t (u t)) (Icc a b) t := by
  have hn : (0:ℝ) < n + 1 := by positivity
  have hb : ∀ t y, ‖F t y‖ ≤ 1 := fun t y => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 t y)]; exact h1 t y
  have hpl : IsPicardLindelof (avg F n) (tmin := a) (tmax := b) ⟨a, left_mem_Icc.2 hab⟩ 0
      ⟨b - a, sub_nonneg.2 hab⟩ 0 1 ⟨2 * (n+1), by positivity⟩ := by
    refine ⟨fun t _ => ?_, fun y _ => ?_, fun t _ y _ => ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      have hFt : Continuous (F t) := hc.comp (by fun_prop : Continuous fun s => (t, s))
      have e := intervalIntegral.integral_interval_sub_interval_comm (μ := MeasureTheory.volume)
        (hFt.intervalIntegrable x (x + 1/(n+1))) (hFt.intervalIntegrable y (y + 1/(n+1)))
        (hFt.intervalIntegrable x y)
      have b1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (f := F t)
        (C := 1) (fun s _ => hb t s)
      have b2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x + 1/(n+1)) (b := y + 1/(n+1))
        (f := F t) (C := 1) (fun s _ => hb t s)
      rw [show y + 1/((n:ℝ)+1) - (x + 1/(n+1)) = y - x by ring] at b2
      rw [Real.dist_eq, Real.dist_eq, avg, avg, ← mul_sub, abs_mul, abs_of_pos hn, e]
      rw [Real.norm_eq_abs, one_mul] at b1 b2
      have b3 := abs_sub (∫ s in x..y, F t s) (∫ s in (x + 1/((n:ℝ)+1))..(y + 1/(n+1)), F t s)
      rw [abs_sub_comm y x] at b1 b2
      change _ ≤ (2 * ((n:ℝ)+1)) * |x - y|
      nlinarith [mul_le_mul_of_nonneg_left (b3.trans (add_le_add b1 b2)) hn.le]
    · exact (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _)).continuousOn
    · have := avg_bounds hc ha n t y
      rw [Real.norm_eq_abs, abs_of_nonneg ((h0 _ _).trans this.1)]
      simpa using this.2.trans (h1 _ _)
    · simp only [sub_self, NNReal.coe_one, one_mul, NNReal.coe_zero, sub_zero]
      exact max_le le_rfl (by linarith)
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

lemma local_solution (hc : Continuous (Function.uncurry F)) (h0 : ∀ t y, 0 ≤ F t y) (h1 : ∀ t y, F t y ≤ 1)
    (ha : ∀ t, Antitone (F t)) {a b : ℝ} (hab : a ≤ b) :
    ∃ u : ℝ → ℝ, u a = 0 ∧ ContinuousOn u (Icc a b) ∧ ∀ t ∈ Ioo a b, HasDerivAt u (F t (u t)) t := by
  choose v hv0 hv using avg_solution hc h0 h1 ha hab
  have hvc : ∀ n, ContinuousOn (v n) (Icc a b) := fun n t ht => (hv n t ht).continuousWithinAt
  have hvd : ∀ n, ∀ t ∈ Ioo a b, HasDerivAt (v n) (avg F n t (v n t)) t := fun n t ht =>
    (hv n t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  -- any two approximations are close
  have hclose : ∀ n m, ∀ t ∈ Icc a b, v n t ≤ v m t + 1/(m+1) := by
    intro n m t ht
    have hm : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
    have := stays_nonpos (D := fun s => v n s - v m s - 1/(m+1))
      (D' := fun s => avg F n s (v n s) - avg F m s (v m s)) ht.1
      ((((hvc n).sub (hvc m)).sub continuousOn_const).mono (Icc_subset_Icc_right ht.2))
      (by simp only [hv0]; linarith) (fun s hs hpos => ?_)
    · linarith
    · have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      refine ⟨((hvd n s hs').sub (hvd m s hs')).sub_const _, ?_⟩
      have b1 := (avg_bounds hc ha n s (v n s)).2
      have b2 := (avg_bounds hc ha m s (v m s)).1
      have b3 := ha s (by linarith : v m s + 1/(m+1) ≤ v n s)
      linarith
  have hlim0 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmon : ∀ {N n : ℕ}, N ≤ n → 1/((n:ℝ)+1) ≤ 1/((N:ℝ)+1) := fun h =>
    one_div_le_one_div_of_le (by positivity) (by have : (_:ℝ) ≤ _ := Nat.cast_le.2 h
                                                 linarith)
  have hcau : ∀ t ∈ Icc a b, ∃ l, Tendsto (fun n => v n t) atTop (𝓝 l) := fun t ht => by
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (fun n : ℕ => 1/((n:ℝ)+1)) ?_ hlim0)
    intro n m N hn hm
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor
    · linarith [hclose n m t ht, hmon hm]
    · linarith [hclose m n t ht, hmon hn]
  choose! u hu using hcau
  have hd : ∀ n, ∀ t ∈ Icc a b, |u t - v n t| ≤ 1/((n:ℝ)+1) := by
    intro n t ht
    rw [abs_sub_le_iff]
    constructor
    · have := le_of_tendsto (hu t ht) (Eventually.of_forall fun m => hclose m n t ht)
      linarith
    · have := ge_of_tendsto ((hu t ht).add hlim0) (Eventually.of_forall fun m => hclose n m t ht)
      have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      linarith
  have huc : ContinuousOn u (Icc a b) := by
    refine TendstoUniformlyOn.continuousOn (F := v) (p := atTop) ?_ (Eventually.of_forall hvc).frequently
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hlim0.eventually_lt_const hε] with n hn t ht
    rw [Real.dist_eq]; exact (hd n t ht).trans_lt hn
  have ha' : a ∈ Icc a b := left_mem_Icc.2 hab
  refine ⟨u, tendsto_nhds_unique (hu a ha') (by simp [hv0]), huc, fun t ht => ?_⟩
  have hut : ContinuousAt u t := (huc t ⟨ht.1.le, ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f := v) (f' := fun n s => avg F n s (v n s))
    (g' := fun s => F s (u s)) (l := atTop) ?_ ?_ ?_
  · rw [Metric.tendstoUniformlyOnFilter_iff]
    intro ε hε
    have hcF : ContinuousAt (Function.uncurry F) (t, u t) := hc.continuousAt
    obtain ⟨δ, hδ, hF⟩ := Metric.continuousAt_iff.1 hcF (ε/2) (by positivity)
    have e1 : ∀ᶠ n : ℕ in atTop, 1/((n:ℝ)+1) < δ/4 := hlim0.eventually_lt_const (by positivity)
    have e2 : ∀ᶠ s in 𝓝 t, |s - t| < δ ∧ |u s - u t| < δ/4 ∧ s ∈ Ioo a b := by
      refine (Metric.ball_mem_nhds t hδ |> fun h => ?_ : ∀ᶠ s in 𝓝 t, |s - t| < δ).and
        ((?_ : ∀ᶠ s in 𝓝 t, |u s - u t| < δ/4).and (Ioo_mem_nhds ht.1 ht.2))
      · filter_upwards [h] with s hs; simpa [Real.dist_eq] using hs
      · filter_upwards [hut (Metric.ball_mem_nhds (u t) (by positivity : 0 < δ/4))] with s hs
        simpa [Real.dist_eq] using hs
    filter_upwards [e1.prod_mk e2] with ⟨n, s⟩ ⟨hn, hs1, hs2, hs3⟩
    simp only at *
    have hds := hd n s ⟨hs3.1.le, hs3.2.le⟩
    rw [abs_sub_lt_iff] at hs2
    rw [abs_sub_le_iff] at hds
    have hnp : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    have near : ∀ y, |y - u t| < δ → |F s y - F t (u t)| < ε/2 := fun y hy => by
      have hxy : dist (s, y) (t, u t) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hs1 hy
      have := hF hxy
      simpa [Real.dist_eq, Function.uncurry] using this
    have n1 := near (u s) (by rw [abs_sub_lt_iff]; constructor <;> linarith)
    have n2 := near (v n s) (by rw [abs_sub_lt_iff]; constructor <;> linarith)
    have n3 := near (v n s + 1/(n+1)) (by rw [abs_sub_lt_iff]; constructor <;> linarith)
    have hb := avg_bounds hc ha n s (v n s)
    rw [abs_sub_lt_iff] at n1 n2 n3
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hb.1, hb.2, n1.1, n1.2, n2.1, n2.2, n3.1, n3.2]
  · have : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
    filter_upwards [(Eventually.of_forall (fun _ => trivial) : ∀ᶠ _ : ℕ in atTop, True).prod_mk this]
      with ⟨n, s⟩ hs
    exact hvd n s hs.2
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hu s ⟨hs.1.le, hs.2.le⟩

/-- global solution on `[a, ∞)` -/
theorem exists_solution (hc : Continuous (Function.uncurry F)) (h0 : ∀ t y, 0 ≤ F t y)
    (h1 : ∀ t y, F t y ≤ 1) (ha : ∀ t, Antitone (F t)) (a : ℝ) :
    ∃ u : ℝ → ℝ, u a = 0 ∧ ContinuousOn u (Ici a) ∧ ∀ t, a < t → HasDerivAt u (F t (u t)) t := by
  choose! B hB0 hBc hBd using fun b (hb : a ≤ b) => local_solution hc h0 h1 ha hb
  have hagree : ∀ b c t, a ≤ t → t ≤ b → t ≤ c → B b t = B c t := by
    intro b c t hat hb hc'
    have hab := hat.trans hb; have hac := hat.trans hc'
    have key : ∀ b c, t ≤ b → t ≤ c → a ≤ b → a ≤ c → B b t ≤ B c t := fun b c hb hc hab hac =>
      ode_le ha hat ((hBc b hab).mono (Icc_subset_Icc_right hb)) ((hBc c hac).mono (Icc_subset_Icc_right hc))
        (by rw [hB0 b hab, hB0 c hac]) (fun s hs => hBd b hab s ⟨hs.1, hs.2.trans_le hb⟩)
        (fun s hs => hBd c hac s ⟨hs.1, hs.2.trans_le hc⟩)
    exact le_antisymm (key b c hb hc' hab hac) (key c b hc' hb hac hab)
  refine ⟨fun t => B (t+1) t, hB0 _ (by linarith), fun t ht => ?_, fun t ht => ?_⟩
  · have ht' : a ≤ t := ht
    have hc1 := hBc (t+1) (by linarith) t ⟨ht', by linarith⟩
    have hnh : Icc a (t+1) ∈ 𝓝[Ici a] t := by
      rw [← Ici_inter_Iic]
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))
    refine ((hc1.mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq ?_ (hagree _ _ _ ht' (by linarith) (by linarith)))
    filter_upwards [hnh] with s hs using hagree _ _ _ hs.1 (by linarith) hs.2
  · have hd := hBd (t+1) (by linarith) t ⟨ht, by linarith⟩
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht (by linarith : t < t+1)] with s hs
    exact hagree _ _ _ hs.1.le (by linarith) hs.2.le
end
end PacingLaw
