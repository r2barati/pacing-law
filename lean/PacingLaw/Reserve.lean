import PacingLaw.Curve
import PacingLaw.GeneralLossUpper
/-! # Upper bound (Theorem 3 (i)): following the law with a small reserve
One potential function handles all buffer levels, protection radii and detectors at once, and needs a
reserve of only `(m+1) + √(½ T ln T)` checks. -/
open Set Filter Topology

namespace PacingLaw
open Roc

/-- Hoeffding's lemma for a step that takes two values -/
lemma two_point {q x y t : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) (hmean : (1-q)*x + q*y ≤ 0)
    (hr : |y - x| ≤ 1) : (1-q) * Real.exp (t*x) + q * Real.exp (t*y) ≤ Real.exp (t^2/8) := by
  have h := mul_le_mul_of_nonneg_left (coin_mgf hq (t*(y-x))) (Real.exp_pos (t*x)).le
  rw [← Real.exp_add] at h
  have e1 : Real.exp (t*x) * (q * Real.exp (t*(y-x)) + (1-q)) =
      (1-q) * Real.exp (t*x) + q * Real.exp (t*y) := by
    rw [mul_add, mul_left_comm, ← Real.exp_add]; ring_nf
  rw [e1] at h
  refine h.trans (Real.exp_le_exp.2 ?_)
  have h2 : (y-x)^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hr
  have h3 := mul_le_mul_of_nonneg_left hmean ht
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
  nlinarith

lemma Step.strictAnti {R : Roc} {e : ℕ} {φ ψ : ℝ → ℝ} (h : Step R e φ ψ) :
    StrictAntiOn ψ (Ico 0 (R.rbar e)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) (h.cont.mono fun x hx => hx.1) fun r hr => ?_
  rw [interior_Ico] at hr
  rw [(h.ode r hr).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (h.pos r ⟨hr.1.le, hr.2⟩)) (sub_pos.2 (h.burn r hr))

namespace IsLaw
variable {R : Roc} {e : ℕ} {φ : ℕ → ℝ → ℝ}

lemma P_zero (h : IsLaw R e φ) (k : ℕ) : P φ k 0 = 1 := by
  unfold P; rw [(h.step k).zero, (h.good k).zero, div_one]

lemma P_anti (h : IsLaw R e φ) (k : ℕ) : AntitoneOn (P φ k) (Ico 0 (R.rbar e)) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, h.P_zero]; exact h.P_le_one k hy
  · exact (h.P_strictAnti k).antitoneOn ⟨h0, hx.2⟩ ⟨h0.trans_le hxy, hy.2⟩ hxy

/-- the burn rate prescribed with `n` steps left and planned budget `c`, at buffer `m = k` -/
noncomputable def burnRate (R : Roc) (e : ℕ) (φ : ℕ → ℝ → ℝ) (k : ℕ) (n c : ℝ) : ℝ :=
  if c / n < R.rbar e then R.G e (1 - P φ k (c/n)) else R.rbar e

lemma burnRate_mem (h : IsLaw R e φ) (k : ℕ) {n c : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c) :
    0 ≤ burnRate R e φ k n c ∧ burnRate R e φ k n c ≤ R.rbar e := by
  unfold burnRate
  split_ifs with h1
  · have := h.P_pos k ⟨div_nonneg hc hn, h1⟩
    exact ⟨G_nonneg (by linarith), G_le_rbar (by linarith)⟩
  · exact ⟨rbar_pos.le, le_rfl⟩

lemma burnRate_zero (h : IsLaw R e φ) (k : ℕ) (n : ℝ) : burnRate R e φ k n 0 = 0 := by
  unfold burnRate
  rw [zero_div, ite_eq_left rbar_pos, h.P_zero, sub_self, G_zero]

/-- where the plan goes after a wait (`c₀`) and after a check (`c₁`) -/
lemma transition (h : IsLaw R e φ) (k n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧
      n * φ (k+1) (c₀ / n) ≤ ((n+1 : ℕ):ℝ) * φ (k+1) (c / (n+1 : ℕ)) ∧
      ((n-e : ℕ):ℝ) * φ (k+1) (c₁ / (n-e : ℕ)) ≤ ((n+1 : ℕ):ℝ) * φ (k+1) (c / (n+1 : ℕ)) ∧
      c₀ + burnRate R e φ k n c₀ ≤ c ∧ c₁ + (e+1) * burnRate R e φ k (n-e : ℕ) c₁ ≤ c ∧
      burnRate R e φ k (n-e : ℕ) c₁ ≤ burnRate R e φ k n c₀ ∧
      burnRate R e φ k n c₀ ≤ burnRate R e φ k (n+1 : ℕ) c ∧
      c₁ ≤ c₀ ∧ c₀ - c₁ ≤ e * R.rbar e := by
  have S := h.step k
  have hrb := rbar_pos (R := R) (e := e)
  have hN : (0:ℝ) < ((n+1 : ℕ):ℝ) := by positivity
  have hMn : ((n-e : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n e
  have hnM : (n:ℝ) - ((n-e : ℕ):ℝ) ≤ e := by
    rw [sub_le_iff_le_add]; exact_mod_cast (by omega : n ≤ e + (n-e))
  have hM0 : (0:ℝ) ≤ ((n-e : ℕ):ℝ) := by positivity
  have hn0 : (0:ℝ) ≤ n := by positivity
  rcases lt_or_ge (c / (n+1 : ℕ)) (R.rbar e) with h1 | h1
  · -- on a curve of positive level `w`
    have hr' : c / (n+1 : ℕ) ∈ Ico 0 (R.rbar e) := ⟨by positivity, h1⟩
    set w := ((n+1 : ℕ):ℝ) * φ (k+1) (c / (n+1 : ℕ)) with hw
    have hw0 : 0 < w := mul_pos hN (S.pos _ hr')
    have hwN : w ≤ ((n+1 : ℕ):ℝ) := by
      have := S.anti (mem_Ici.2 le_rfl) hr'.1 hr'.1
      rw [S.zero] at this; rw [hw]; nlinarith
    obtain ⟨ψ, hψ, hcurve⟩ := exists_step (h.good k)
    have hψeq := step_unique (h.good k) hψ S
    obtain ⟨b, hbw, hbc, hbd, hb⟩ := hcurve w hw0
    have hb' : ∀ x, w ≤ x → 0 ≤ b x ∧ x * φ (k+1) (b x / x) = w := fun x hx => by
      obtain ⟨a1, a2⟩ := hb x hx
      have hx0 : 0 < x := hw0.trans_le hx
      rw [hψeq _ (div_nonneg a1 hx0.le)] at a2; exact ⟨a1, a2⟩
    have hin : ∀ x, w ≤ x → b x / x ∈ Ico 0 (R.rbar e) := fun x hx => by
      have hx0 : 0 < x := hw0.trans_le hx
      refine ⟨div_nonneg (hb' x hx).1 hx0.le, ?_⟩
      by_contra hcon; push Not at hcon
      have := (hb' x hx).2; rw [S.vanish _ hcon] at this; linarith
    have hbN : b ((n+1 : ℕ):ℝ) = c := by
      have a1 := hin _ hwN
      have a2 : φ (k+1) (b ((n+1 : ℕ):ℝ) / ((n+1 : ℕ):ℝ)) = φ (k+1) (c / ((n+1 : ℕ):ℝ)) := by
        have := (hb' _ hwN).2.trans hw
        exact mul_left_cancel₀ hN.ne' this
      have a3 := S.strictAnti.injOn a1 hr' a2
      field_simp at a3; exact a3
    set A : ℝ → ℝ := fun x => R.G e (1 - P φ k (b x / x)) with hA
    have hrate : ∀ x, w ≤ x → burnRate R e φ k x (b x) = A x := fun x hx => by
      unfold burnRate; rw [ite_eq_left (hin x hx).2]
    have hσ : ∀ x y, w ≤ x → x ≤ y → b x / x ≤ b y / y := fun x y hx hxy => by
      by_contra hcon; push Not at hcon
      have := S.strictAnti (hin y (hx.trans hxy)) (hin x hx) hcon
      have e1 := (hb' x hx).2; have e2 := (hb' y (hx.trans hxy)).2
      have hx0 : 0 < x := hw0.trans_le hx
      have hp := S.pos _ (hin x hx)
      nlinarith
    have hAm : ∀ x y, w ≤ x → x ≤ y → A x ≤ A y := fun x y hx hxy => by
      have hy := hx.trans hxy
      refine G_mono ?_ (by linarith [h.P_pos k (hin y hy)])
      linarith [h.P_anti k (hin x hx) (hin y hy) (hσ x y hx hxy)]
    have hbd' : ∀ x, w < x → HasDerivAt b (A x) x := fun x hx => by
      have hx0 : 0 < x := hw0.trans hx
      have hi := hin x hx.le
      refine (hbd x hx).congr_deriv ?_
      have hp0 := h.pos k _ hi
      have e1 : w / (x * φ k (b x / x)) = P φ k (b x / x) := by
        rw [← (hb' x hx.le).2]; unfold P; field_simp
      rw [e1, max_eq_right (by linarith [h.P_le_one k hi])]
    have hAw : A w = 0 := by simp only [hA]; rw [hbw, zero_div, h.P_zero, sub_self, G_zero]
    have hinc : ∀ x y, w ≤ x → x ≤ y → A x * (y-x) ≤ b y - b x ∧ b y - b x ≤ A y * (y-x) := by
      intro x y hx hxy
      have hcI : ContinuousOn b (Icc x y) := hbc.mono fun z hz => hx.trans hz.1
      have hdI : DifferentiableOn ℝ b (interior (Icc x y)) := fun z hz => by
        rw [interior_Icc] at hz
        exact (hbd' z (hx.trans_lt hz.1)).differentiableAt.differentiableWithinAt
      constructor
      · exact (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv hcI hdI (fun z hz => by
          rw [interior_Icc] at hz
          rw [(hbd' z (hx.trans_lt hz.1)).deriv]; exact hAm x z hx hz.1.le)
          x (left_mem_Icc.2 hxy) y (right_mem_Icc.2 hxy) hxy
      · exact (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le hcI hdI (fun z hz => by
          rw [interior_Icc] at hz
          rw [(hbd' z (hx.trans_lt hz.1)).deriv]; exact hAm z y (hx.trans hz.1.le) hz.2.le)
          x (left_mem_Icc.2 hxy) y (right_mem_Icc.2 hxy) hxy
    have hA0 : ∀ x, w ≤ x → 0 ≤ A x ∧ A x ≤ R.rbar e := fun x hx => by
      have := h.P_pos k (hin x hx)
      exact ⟨G_nonneg (by linarith), G_le_rbar (by linarith)⟩
    -- extend the curve by `0` below `w`: evaluate it at `max x w`
    set C : ℝ → ℝ := fun x => b (max x w) with hC
    have hmw : ∀ x, w ≤ max x w := fun x => le_max_right _ _
    have hCr : ∀ x, burnRate R e φ k x (C x) = if x ≤ w then 0 else A x := fun x => by
      split_ifs with hx
      · simp only [hC]; rw [max_eq_right hx, hbw, h.burnRate_zero]
      · push Not at hx
        simp only [hC]; rw [max_eq_left hx.le]; exact hrate x hx.le
    have hCr' : ∀ x, burnRate R e φ k x (C x) = A (max x w) := fun x => by
      rw [hCr]; split_ifs with hx
      · rw [max_eq_right hx, hAw]
      · push Not at hx; rw [max_eq_left hx.le]
    have hCv : ∀ x, 0 ≤ x → x * φ (k+1) (C x / x) ≤ w := fun x hx => by
      rcases le_total x w with h2 | h2
      · simp only [hC]; rw [max_eq_right h2, hbw, zero_div, S.zero, mul_one]; exact h2
      · simp only [hC]; rw [max_eq_left h2]; exact (hb' x h2).2.le
    -- lower bound on increments, also across `w`
    have hlow : ∀ x y, x ≤ y → A (max x w) * (y - x) ≤ C y - C x := fun x y hxy => by
      have hmm : max x w ≤ max y w := max_le_max hxy le_rfl
      have h3 := (hinc _ _ (hmw x) hmm).1
      rcases le_total x w with h2 | h2
      · rw [max_eq_right h2, hAw, zero_mul] at h3 ⊢
        simp only [hC]; rw [max_eq_right h2]; exact h3
      · rw [max_eq_left h2, max_eq_left (h2.trans hxy)] at h3
        simp only [hC]; rw [max_eq_left h2, max_eq_left (h2.trans hxy)]; exact h3
    have hCN : C ((n+1 : ℕ):ℝ) = c := by simp only [hC]; rw [max_eq_left hwN, hbN]
    have hnN : (n:ℝ) ≤ ((n+1 : ℕ):ℝ) := by push_cast; linarith
    refine ⟨C n, C (n-e : ℕ), (hb' _ (hmw _)).1, (hb' _ (hmw _)).1, hCv _ hn0, hCv _ hM0,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hCr']; have := hlow n _ hnN
      rw [hCN] at this; push_cast at this; linarith
    · rw [hCr']
      rcases Nat.eq_zero_or_pos (n-e) with h2 | h2
      · rw [h2, Nat.cast_zero, max_eq_right hw0.le, hAw, mul_zero, add_zero, ← hCN]
        have := hlow 0 ((n+1 : ℕ):ℝ) hN.le
        rw [max_eq_right hw0.le, hAw, zero_mul] at this; linarith
      · have h3 := hlow (n-e : ℕ) _ (hMn.trans hnN)
        have h4 : ((n+1 : ℕ):ℝ) - ((n-e : ℕ):ℝ) = e + 1 := by
          rw [Nat.cast_sub (by omega : e ≤ n)]; push_cast; ring
        rw [hCN, h4] at h3; linarith
    · rw [hCr', hCr']; exact hAm _ _ (hmw _) (max_le_max hMn le_rfl)
    · have h2 := hrate _ hwN
      rw [hbN] at h2
      rw [hCr', h2]; exact hAm _ _ (hmw _) (max_le hnN hwN)
    · have h2 := hlow (n-e : ℕ) n hMn
      have := mul_nonneg (hA0 _ (hmw ((n-e : ℕ):ℝ))).1 (sub_nonneg.2 hMn); linarith
    · have hmm : max ((n-e : ℕ):ℝ) w ≤ max (n:ℝ) w := max_le_max hMn le_rfl
      have h2 := (hinc _ _ (hmw _) hmm).2
      have h3 : max (n:ℝ) w - max ((n-e : ℕ):ℝ) w ≤ e := by
        rcases le_total (n:ℝ) w with h4 | h4
        · rw [max_eq_right h4, max_eq_right (hMn.trans h4), sub_self]; positivity
        · rw [max_eq_left h4]; linarith [le_max_left ((n-e : ℕ):ℝ) w]
      have h4 := hA0 _ (hmw (n:ℝ))
      have h5 := sub_nonneg.2 hmm
      calc C n - C (n-e : ℕ) ≤ A (max n w) * (max (n:ℝ) w - max ((n-e : ℕ):ℝ) w) := h2
        _ ≤ R.rbar e * e := mul_le_mul h4.2 h3 h5 hrb.le
        _ = e * R.rbar e := mul_comm _ _
  · -- the plan already covers everything: keep exactly `r̄` per step
    have hcN : R.rbar e * ((n+1 : ℕ):ℝ) ≤ c := (le_div_iff₀ hN).1 h1
    have hrate : ∀ x : ℕ, burnRate R e φ k x (R.rbar e * x) ≤ R.rbar e ∧
        (x = 0 → burnRate R e φ k x (R.rbar e * x) = 0) ∧
        (0 < x → burnRate R e φ k x (R.rbar e * x) = R.rbar e) := fun x => by
      refine ⟨(h.burnRate_mem k (by positivity) (by positivity)).2, fun hx => ?_, fun hx => ?_⟩
      · rw [hx, Nat.cast_zero, mul_zero, h.burnRate_zero]
      · have : (0:ℝ) < x := by exact_mod_cast hx
        unfold burnRate; rw [mul_div_cancel_right₀ _ this.ne', ite_eq_right (lt_irrefl _)]
    have hval : ∀ x : ℕ, (x:ℝ) * φ (k+1) (R.rbar e * x / x) = 0 := fun x => by
      rcases Nat.eq_zero_or_pos x with hx | hx
      · rw [hx]; simp
      · have : (0:ℝ) < x := by exact_mod_cast hx
        rw [mul_div_cancel_right₀ _ this.ne', S.vanish _ le_rfl, mul_zero]
    have hv0 : 0 ≤ ((n+1 : ℕ):ℝ) * φ (k+1) (c / (n+1 : ℕ)) := by rw [S.vanish _ h1, mul_zero]
    have htop : burnRate R e φ k (n+1 : ℕ) c = R.rbar e := by
      unfold burnRate; rw [ite_eq_right (not_lt.2 h1)]
    push_cast at hcN
    refine ⟨R.rbar e * n, R.rbar e * (n-e : ℕ), by positivity, by positivity,
      by rw [hval]; exact hv0, by rw [hval]; exact hv0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [(hrate n).1]
    · rcases Nat.eq_zero_or_pos (n-e) with h2 | h2
      · rw [(hrate (n-e)).2.1 h2, h2]; simpa using hc
      · rw [(hrate (n-e)).2.2 h2, Nat.cast_sub (by omega : e ≤ n)]; linarith
    · rcases Nat.eq_zero_or_pos (n-e) with h2 | h2
      · rw [(hrate (n-e)).2.1 h2]; exact (h.burnRate_mem k hn0 (by positivity)).1
      · rw [(hrate (n-e)).2.2 h2, (hrate n).2.2 (by omega)]
    · rw [htop]; exact (hrate n).1
    · exact mul_le_mul_of_nonneg_left hMn hrb.le
    · rw [← mul_sub]; nlinarith

set_option maxHeartbeats 1000000 in
/-- the potential argument -/
lemma potential (h : IsLaw R e φ) {t : ℝ} (ht : 0 ≤ t) (T : ℕ) : ∀ k n b : ℕ, n ≤ T → ∀ c : ℝ, 0 ≤ c →
    val R e (fun n => (n:ℝ)) (k+1) n b ≤ n * φ (k+1) (c/n) +
      T * Real.exp (t * (c - b + ((e+1) * burnRate R e φ k n c + k)) + n * (t^2/8))
  | k, 0, b, _, c, hc => by
      rw [val_done, Nat.cast_zero, zero_mul, zero_add]; positivity
  | k, n+1, 0, hn, c, hc => by
      rw [val_no_budget]
      have h1 := (h.burnRate_mem k (n := ((n+1 : ℕ):ℝ)) (c := c) (by positivity) hc).1
      have h2 : 1 ≤ Real.exp (t * (c - (0:ℕ) + ((e+1) * burnRate R e φ k (n+1 : ℕ) c + k)) + (n+1 : ℕ) * (t^2/8)) := by
        refine Real.one_le_exp ?_
        rw [Nat.cast_zero, sub_zero]; positivity
      have h3 : ((n+1-k : ℕ):ℝ) ≤ T := by exact_mod_cast (Nat.sub_le _ _).trans hn
      have h4 : 0 ≤ ((n+1 : ℕ):ℝ) * φ (k+1) (c/(n+1 : ℕ)) :=
        mul_nonneg (by positivity) (h.nonneg _ _ (by positivity))
      have h5 : (0:ℝ) ≤ T := by positivity
      nlinarith
  | k, n+1, b+1, hn, c, hc => by
      have hℓ : ∀ n : ℕ, (0:ℝ) ≤ n := fun n => by positivity
      have hT : (0:ℝ) ≤ T := by positivity
      have he0 : (0:ℝ) ≤ e := by positivity
      have hN : (0:ℝ) < ((n+1 : ℕ):ℝ) := by positivity
      have hrbd := rbar_le (R := R) (e := e)
      obtain ⟨c₀, c₁, hc0, hc1, v0, v1, p0, p1, r1, r0, m1, m2⟩ := h.transition k n hc
      set a := burnRate R e φ k ((n+1 : ℕ):ℝ) c with ha
      set a₀ := burnRate R e φ k (n:ℝ) c₀ with ha0
      set a₁ := burnRate R e φ k ((n-e : ℕ):ℝ) c₁ with ha1
      have ba := h.burnRate_mem k hN.le hc
      have ba0 := h.burnRate_mem k (hℓ n) hc0
      have ba1 := h.burnRate_mem k (hℓ (n-e)) hc1
      rw [← ha] at ba; rw [← ha0] at ba0; rw [← ha1] at ba1
      -- the check rate, its burn rate and its cover
      obtain ⟨q, hq, hqa, hcov⟩ : ∃ q ∈ Icc (0:ℝ) 1, q * (1 - e*a) = a ∧
          (1 - R.f q) * (((n+1 : ℕ):ℝ) * φ k (c/(n+1 : ℕ))) ≤ ((n+1 : ℕ):ℝ) * φ (k+1) (c/(n+1 : ℕ)) := by
        have inv : ∀ y ≤ 1, R.g y * (1 - e * R.G e y) = R.G e y := fun y hy => by
          have := den_pos (R := R) (e := e) hy
          have h1 : 1 - e * R.G e y = 1 / (1 + e * R.g y) := by unfold G; field_simp; ring
          rw [h1, mul_one_div]; rfl
        have hr0 : 0 ≤ c / ((n+1 : ℕ):ℝ) := by positivity
        rcases lt_or_ge (c / ((n+1 : ℕ):ℝ)) (R.rbar e) with h1 | h1
        · have hi : c / ((n+1 : ℕ):ℝ) ∈ Ico 0 (R.rbar e) := ⟨hr0, h1⟩
          have hy : 1 - P φ k (c / ((n+1 : ℕ):ℝ)) ≤ 1 := by linarith [h.P_pos k hi]
          have hm := R.g_mem hy
          have hae : a = R.G e (1 - P φ k (c / ((n+1 : ℕ):ℝ))) := by
            rw [ha]; unfold burnRate; rw [ite_eq_left h1]
          refine ⟨_, hm.1, by rw [hae]; exact inv _ hy, ?_⟩
          have hp := h.pos k _ hi
          have e1 : ((n+1 : ℕ):ℝ) * φ (k+1) (c/(n+1 : ℕ)) =
              P φ k (c/(n+1 : ℕ)) * (((n+1 : ℕ):ℝ) * φ k (c/(n+1 : ℕ))) := by unfold P; field_simp
          rw [e1]
          exact mul_le_mul_of_nonneg_right (by linarith [hm.2]) (mul_nonneg hN.le hp.le)
        · have hm := R.g_mem le_rfl
          have hae : a = R.G e 1 := by rw [ha]; unfold burnRate; rw [ite_eq_right (not_lt.2 h1)]; rfl
          refine ⟨_, hm.1, by rw [hae]; exact inv _ le_rfl, ?_⟩
          rw [le_antisymm (R.le_one _ hm.1) hm.2, sub_self, zero_mul]
          exact mul_nonneg hN.le (h.nonneg _ _ hr0)
      refine (val_step_le hℓ k n b hq).trans (max_le ?_ ?_)
      · -- a strike now
        have hf0 := sub_nonneg.2 (R.le_one q hq)
        have hf1 : 1 - R.f q ≤ 1 := by linarith [R.nonneg hq]
        match k with
        | 0 =>
          rw [val_zero]
          rw [h.base] at hcov
          refine le_trans (by simpa using hcov) (le_add_of_nonneg_right (by positivity))
        | j+1 =>
          have ih := h.potential ht T j n (b+1) (by omega) c hc
          have bj := h.burnRate_mem j (hℓ n) hc
          have h1 : n * φ (j+1) (c/n) ≤ ((n+1 : ℕ):ℝ) * φ (j+1) (c/(n+1 : ℕ)) := by
            have hnn : (n:ℝ) ≤ ((n+1 : ℕ):ℝ) := by push_cast; linarith
            rcases Nat.eq_zero_or_pos n with h0 | h0
            · rw [h0, Nat.cast_zero, zero_mul]
              exact mul_nonneg (by positivity) (h.nonneg _ _ (by positivity))
            · have h0' : (0:ℝ) < n := by exact_mod_cast h0
              refine mul_le_mul hnn ?_ (h.nonneg _ _ (by positivity)) hN.le
              exact (h.step j).anti (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity))
                (div_le_div_of_nonneg_left hc h0' hnn)
          have h2 : Real.exp (t * (c - (b+1 : ℕ) + ((e+1) * burnRate R e φ j n c + j)) + n * (t^2/8)) ≤
              Real.exp (t * (c - (b+1 : ℕ) + ((e+1) * a + (j+1 : ℕ))) + (n+1 : ℕ) * (t^2/8)) := by
            refine Real.exp_le_exp.2 (add_le_add (mul_le_mul_of_nonneg_left ?_ ht) ?_)
            · have h3 : ((e:ℝ)+1) * burnRate R e φ j n c ≤ 1 := by nlinarith [bj.2]
              have h4 : 0 ≤ ((e:ℝ)+1) * a := mul_nonneg (by positivity) ba.1
              push_cast; linarith
            · exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
          have hE := mul_le_mul_of_nonneg_left h2 hT
          have hE0 : 0 ≤ T * Real.exp (t * (c - (b+1 : ℕ) + ((e+1) * burnRate R e φ j n c + j)) + n * (t^2/8)) := by
            positivity
          calc (1 - R.f q) * val R e (fun n => (n:ℝ)) (j+1) n (b+1)
              ≤ (1 - R.f q) * (n * φ (j+1) (c/n) +
                T * Real.exp (t * (c - (b+1 : ℕ) + ((e+1) * burnRate R e φ j n c + j)) + n * (t^2/8))) :=
                mul_le_mul_of_nonneg_left ih hf0
            _ ≤ _ := by
                rw [mul_add]
                refine add_le_add ((mul_le_mul_of_nonneg_left h1 hf0).trans hcov) ?_
                nlinarith
      · -- a wait
        have iw := h.potential ht T k n (b+1) (by omega) c₀ hc0
        have ic := h.potential ht T k (n-e) b (by omega) c₁ hc1
        rw [← ha0] at iw; rw [← ha1] at ic
        set x := c₀ - c + (e+1) * (a₀ - a) with hx
        set y := 1 + c₁ - c + (e+1) * (a₁ - a) with hy
        set Z := t * (c - (b+1 : ℕ) + ((e+1) * a + k)) + n * (t^2/8) with hZ
        have hmean : (1-q)*x + q*y ≤ 0 := by
          have h1 : x ≤ -a := by rw [hx]; nlinarith
          have h2 : y ≤ 1 - (e+1)*a := by rw [hy]; linarith
          have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hq.2)
          have := mul_le_mul_of_nonneg_left h2 hq.1
          nlinarith
        have hrange : |y - x| ≤ 1 := by
          have h1 : y - x = 1 - (c₀ - c₁) - (e+1) * (a₀ - a₁) := by rw [hx, hy]; ring
          have h2 : 0 ≤ ((e:ℝ)+1) * (a₀ - a₁) := mul_nonneg (by positivity) (sub_nonneg.2 r1)
          have h3 : ((e:ℝ)+1) * (a₀ - a₁) ≤ 1 := by nlinarith [ba0.2, ba1.1]
          have h4 : e * R.rbar e ≤ 1 := by nlinarith [rbar_pos (R := R) (e := e)]
          rw [h1, abs_le]; constructor <;> linarith
        have e0 : t * (c₀ - (b+1 : ℕ) + ((e+1) * a₀ + k)) + n * (t^2/8) = t*x + Z := by rw [hx, hZ]; ring
        have e1 : t * (c₁ - b + ((e+1) * a₁ + k)) + n * (t^2/8) = t*y + Z := by
          rw [hy, hZ]; push_cast; ring
        have e2 : t * (c - (b+1 : ℕ) + ((e+1) * a + k)) + (n+1 : ℕ) * (t^2/8) = t^2/8 + Z := by
          rw [hZ]; push_cast; ring
        have hmono : Real.exp (t * (c₁ - b + ((e+1) * a₁ + k)) + (n-e : ℕ) * (t^2/8)) ≤ Real.exp (t*y + Z) := by
          rw [← e1]
          refine Real.exp_le_exp.2 (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity)))
          exact_mod_cast Nat.sub_le n e
        rw [e0, Real.exp_add] at iw
        rw [e2, Real.exp_add]
        rw [Real.exp_add (t*y) Z] at hmono
        have hZ0 := (Real.exp_pos Z).le
        have key := mul_le_mul_of_nonneg_right (two_point hq ht hmean hrange) (mul_nonneg hT hZ0)
        have ic' := ic.trans (add_le_add v1 (mul_le_mul_of_nonneg_left hmono hT))
        have iw' := iw.trans (add_le_add v0 le_rfl)
        have j0 := mul_le_mul_of_nonneg_left iw' (sub_nonneg.2 hq.2)
        have j1 := mul_le_mul_of_nonneg_left ic' hq.1
        have key' := add_le_add (le_refl (((n+1 : ℕ):ℝ) * φ (k+1) (c / (n+1 : ℕ)))) key
        refine (add_le_add j0 j1).trans (le_trans (le_of_eq ?_) (key'.trans (le_of_eq ?_)))
        · ring
        · ring
termination_by k n _ => (k, n)
decreasing_by all_goals simp_wf; omega

/-- **Theorem 3 (i)**, with the smaller reserve `K = (m+1) + √(½ T ln T)`:
`V_m(T,B) ≤ U_m(T, B-K) + 1` for every buffer, detector and protection radius. -/
theorem upper_bound (h : IsLaw R e φ) (m : ℕ) {T B : ℕ} (hT : 0 < T)
    (hB : (m + 1) + √(T * Real.log T / 2) ≤ B) :
    val R e (fun n => (n:ℝ)) (m+1) T B ≤
      T * φ (m+1) ((B - ((m + 1) + √(T * Real.log T / 2))) / T) + 1 := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  set s := √(T * Real.log T / 2) with hs
  have hlog : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  have hs2 : s^2 = T * Real.log T / 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set c := (B:ℝ) - ((m+1) + s) with hc
  have hc0 : 0 ≤ c := sub_nonneg.2 hB
  have ht : 0 ≤ 4*s/T := by positivity
  refine (h.potential ht T m T B le_rfl c hc0).trans (add_le_add le_rfl ?_)
  have h1 := (h.burnRate_mem m hT'.le hc0).2
  have h2 := rbar_le (R := R) (e := e)
  have h3 : ((e:ℝ)+1) * burnRate R e φ m T c ≤ 1 := by
    have : (0:ℝ) ≤ e := by positivity
    nlinarith
  have h4 : 4*s/T * (c - B + ((e+1) * burnRate R e φ m T c + m)) + T * ((4*s/T)^2/8) ≤ -Real.log T := by
    have h5 : 4*s/T * (c - B + ((e+1) * burnRate R e φ m T c + m)) ≤ 4*s/T * (-s) :=
      mul_le_mul_of_nonneg_left (by rw [hc]; linarith) ht
    have h6 : 4*s/T * (-s) + T * ((4*s/T)^2/8) = - Real.log T := by field_simp; nlinarith [hs2]
    linarith
  have h7 := Real.exp_le_exp.2 h4
  rw [Real.exp_neg, Real.exp_log hT'] at h7
  calc T * Real.exp _ ≤ T * (T:ℝ)⁻¹ := mul_le_mul_of_nonneg_left h7 hT'.le
    _ = 1 := mul_inv_cancel₀ hT'.ne'
end IsLaw
end PacingLaw
