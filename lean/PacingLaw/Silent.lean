import PacingLaw.SilentLaw
/-! # Silent failures (Theorem 5): the game and the lower bound
The defender sees scores and its own checks, and is never told of an unchecked strike.  The adversary sees
everything except the current score.  `k = m + 1` strikes must succeed; a check protects `d = e + 1` steps. -/
open Set MeasureTheory

namespace PacingLaw
namespace Silent
open Roc

/-- scores `x ∈ Ω`: calm scores have law `μ`, strike scores have density `L ≤ 1/κ` with respect to `μ`,
and `f` is the ROC curve: the best strike-check rate among tests with false-check rate `q` -/
structure Detector (R : Roc) (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  L : Ω → ℝ
  meas : Measurable L
  nonneg : ∀ x, 0 ≤ L x
  bdd : ∀ x, R.κ * L x ≤ 1
  mass : ∫ x, L x ∂μ = 1
  sound : ∀ t : Ω → ℝ, Measurable t → (∀ x, t x ∈ Icc (0:ℝ) 1) → ∫ x, L x * t x ∂μ ≤ R.f (∫ x, t x ∂μ)
  attain : ∀ q ∈ Icc (0:ℝ) 1, ∃ t : Ω → ℝ, Measurable t ∧ (∀ x, t x ∈ Icc (0:ℝ) 1) ∧
    ∫ x, t x ∂μ = q ∧ ∫ x, L x * t x ∂μ = R.f q

/-- a defender with memory `S` (for example, all past scores and checks): it checks score `x` with probability
`δ s x`; the memory then depends only on the score and on whether it checked.  `bud s` checks are left. -/
structure Policy (Ω S : Type) [MeasurableSpace Ω] [MeasurableSpace S] where
  δ : S → Ω → ℝ
  next : S → Ω → Bool → S
  bud : S → ℕ
  δ_meas : Measurable (Function.uncurry δ)
  next_meas : ∀ c, Measurable fun p : S × Ω => next p.1 p.2 c
  δ_mem : ∀ s x, δ s x ∈ Icc (0:ℝ) 1
  spend : ∀ s x, 0 < δ s x → bud (next s x true) + 1 ≤ bud s
  keep : ∀ s x, bud (next s x false) ≤ bud s

section
variable {R : Roc} {e : ℕ} {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  (D : Detector R Ω) (π : Policy Ω S)

/-- mean of `u` (no check) and `v` (check) after a calm step -/
noncomputable def calm (u v : S → ℝ) (s : S) : ℝ :=
  ∫ x, ((1 - π.δ s x) * u (π.next s x false) + π.δ s x * v (π.next s x true)) ∂D.μ

/-- mean of `u` after a strike, counting only strikes that are not checked -/
noncomputable def strike (u : S → ℝ) (s : S) : ℝ :=
  ∫ x, (D.L x * ((1 - π.δ s x) * u (π.next s x false))) ∂D.μ

/-- the worst-case loss from memory `s` with `n` steps left when `k` more strikes must succeed: the adversary
knows `k`, `n` and `s`, and strikes or waits.  A strike that is checked is caught and ends the game.
The loss is the number of steps left when the last strike succeeds. -/
noncomputable def loss (e : ℕ) : ℕ → ℕ → S → ℝ
  | 0, n, _ => n + 1
  | _+1, 0, _ => 0
  | k+1, n+1, s => max (strike D π (loss e k n) s) (calm D π (loss e (k+1) n) (loss e (k+1) (n-e)) s)
termination_by k n _ => (k, n)
decreasing_by all_goals simp_wf; omega

/-! ### Bookkeeping: bounded measurable functions of the memory -/

def Nice (u : S → ℝ) : Prop := Measurable u ∧ ∃ M, ∀ s, |u s| ≤ M

lemma Nice.const (c : ℝ) : Nice (fun _ : S => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩
lemma Nice.add {u v : S → ℝ} (hu : Nice u) (hv : Nice v) : Nice (fun s => u s + v s) := by
  obtain ⟨m, M, h⟩ := hu; obtain ⟨m', M', h'⟩ := hv
  exact ⟨m.add m', M + M', fun s => (abs_add_le _ _).trans (add_le_add (h s) (h' s))⟩
lemma Nice.mul {u v : S → ℝ} (hu : Nice u) (hv : Nice v) : Nice (fun s => u s * v s) := by
  obtain ⟨m, M, h⟩ := hu; obtain ⟨m', M', h'⟩ := hv
  exact ⟨m.mul m', M * M', fun s => by
    rw [abs_mul]; exact mul_le_mul (h s) (h' s) (abs_nonneg _) ((abs_nonneg _).trans (h s))⟩
lemma Nice.smul {u : S → ℝ} (c : ℝ) (hu : Nice u) : Nice (fun s => c * u s) := (Nice.const c).mul hu
lemma Nice.pow {u : S → ℝ} (hu : Nice u) : ∀ j : ℕ, Nice (fun s => u s ^ j)
  | 0 => by simpa using Nice.const 1
  | j+1 => by simpa [pow_succ] using (Nice.pow hu j).mul hu
lemma Nice.sup {u v : S → ℝ} (hu : Nice u) (hv : Nice v) : Nice (fun s => max (u s) (v s)) := by
  obtain ⟨m, M, h⟩ := hu; obtain ⟨m', M', h'⟩ := hv
  exact ⟨m.max m', max M M', fun s => abs_max_le_max_abs_abs.trans (max_le_max (h s) (h' s))⟩

lemma L_le (x : Ω) : D.L x ≤ 1 / R.κ := by rw [le_div_iff₀ R.κ_pos, mul_comm]; exact D.bdd x

lemma integrable_of_bdd {t : Ω → ℝ} (h : Measurable t) (M : ℝ) (hM : ∀ x, |t x| ≤ M) : Integrable t D.μ :=
  have := D.prob
  Integrable.of_bound h.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

lemma δ_meas' (s : S) : Measurable (π.δ s) := π.δ_meas.comp measurable_prodMk_left
lemma next_meas' (c : Bool) (s : S) : Measurable fun x => π.next s x c := (π.next_meas c).comp measurable_prodMk_left

lemma int_no {u : S → ℝ} (hu : Nice u) (s : S) :
    Integrable (fun x => (1 - π.δ s x) * u (π.next s x false)) D.μ := by
  obtain ⟨m, M, h⟩ := hu
  refine integrable_of_bdd D ((measurable_const.sub (δ_meas' π s)).mul (m.comp (next_meas' π _ s))) M fun x => ?_
  have hd := π.δ_mem s x
  rw [abs_mul, abs_of_nonneg (by linarith [hd.2])]
  have := h (π.next s x false); have := abs_nonneg (u (π.next s x false))
  nlinarith [hd.1]

lemma int_yes {u : S → ℝ} (hu : Nice u) (s : S) :
    Integrable (fun x => π.δ s x * u (π.next s x true)) D.μ := by
  obtain ⟨m, M, h⟩ := hu
  refine integrable_of_bdd D ((δ_meas' π s).mul (m.comp (next_meas' π _ s))) M fun x => ?_
  have hd := π.δ_mem s x
  rw [abs_mul, abs_of_nonneg hd.1]
  have := h (π.next s x true); have := abs_nonneg (u (π.next s x true))
  nlinarith [hd.2]

lemma int_calm {u v : S → ℝ} (hu : Nice u) (hv : Nice v) (s : S) : Integrable
    (fun x => (1 - π.δ s x) * u (π.next s x false) + π.δ s x * v (π.next s x true)) D.μ :=
  (int_no D π hu s).add (int_yes D π hv s)

lemma int_strike {u : S → ℝ} (hu : Nice u) (s : S) :
    Integrable (fun x => D.L x * ((1 - π.δ s x) * u (π.next s x false))) D.μ :=
  (int_no D π hu s).bdd_mul (c := 1 / R.κ) D.meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (D.nonneg x)]; exact L_le D x)

/-- probability of a check on a calm step -/
noncomputable def rate (s : S) : ℝ := ∫ x, π.δ s x ∂D.μ

lemma int_δ (s : S) : Integrable (π.δ s) D.μ :=
  integrable_of_bdd D (δ_meas' π s) 1 fun x => by rw [abs_of_nonneg (π.δ_mem s x).1]; exact (π.δ_mem s x).2

lemma rate_mem (s : S) : rate D π s ∈ Icc (0:ℝ) 1 := by
  have := D.prob
  refine ⟨integral_nonneg fun x => (π.δ_mem s x).1, ?_⟩
  have := integral_mono (int_δ D π s) (integrable_const (1:ℝ)) fun x => (π.δ_mem s x).2
  simpa [rate] using this

lemma calm_lin {u₁ v₁ u₂ v₂ : S → ℝ} (h1 : Nice u₁) (h2 : Nice v₁) (h3 : Nice u₂) (h4 : Nice v₂)
    (a b c d : ℝ) (s : S) :
    calm D π (fun s => a * u₁ s + b * u₂ s + c) (fun s => a * v₁ s + b * v₂ s + d) s =
      a * calm D π u₁ v₁ s + b * calm D π u₂ v₂ s + c * (1 - rate D π s) + d * rate D π s := by
  have := D.prob
  have i1 := (int_calm D π h1 h2 s).const_mul a
  have i2 := (int_calm D π h3 h4 s).const_mul b
  have i3 : Integrable (fun x => c * (1 - π.δ s x)) D.μ :=
    ((integrable_const (μ := D.μ) (1:ℝ)).sub (int_δ D π s)).const_mul c
  have i4 := (int_δ D π s).const_mul d
  have e1 : (1 - rate D π s) = ∫ x, ((1:ℝ) - π.δ s x) ∂D.μ := by
    rw [integral_sub (integrable_const _) (int_δ D π s)]; simp [rate]
  rw [e1]
  unfold calm rate
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i1 i2, ← integral_add (i1.fun_add i2) i3, ← integral_add ((i1.fun_add i2).fun_add i3) i4]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only; ring

lemma strike_lin {u : S → ℝ} (hu : Nice u) (a b : ℝ) (s : S) :
    strike D π (fun s => a * u s + b) s = a * strike D π u s + b * strike D π (fun _ => 1) s := by
  have i1 := (int_strike D π hu s).const_mul a
  have i2 := (int_strike D π (Nice.const 1) s).const_mul b
  unfold strike
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only; ring

/-- pointwise comparison, allowing the two branches of a step to compensate each other -/
lemma step_mono {u v w u' v' w' : S → ℝ} (hu : Nice u) (hv : Nice v) (hw : Nice w)
    (hu' : Nice u') (hv' : Nice v') (hw' : Nice w') (s : S)
    (h1 : ∀ x, u (π.next s x false) + D.L x * w (π.next s x false) ≤
      u' (π.next s x false) + D.L x * w' (π.next s x false))
    (h2 : ∀ x, 0 < π.δ s x → v (π.next s x true) ≤ v' (π.next s x true)) :
    calm D π u v s + strike D π w s ≤ calm D π u' v' s + strike D π w' s := by
  have i1 := int_calm D π hu hv s
  have i2 := int_calm D π hu' hv' s
  unfold calm strike
  rw [← integral_add i1 (int_strike D π hw s), ← integral_add i2 (int_strike D π hw' s)]
  refine integral_mono (i1.fun_add (int_strike D π hw s)) (i2.fun_add (int_strike D π hw' s)) fun x => ?_
  have hd := π.δ_mem s x
  have a1 := mul_le_mul_of_nonneg_left (h1 x) (sub_nonneg.2 hd.2)
  have a2 : π.δ s x * v (π.next s x true) ≤ π.δ s x * v' (π.next s x true) := by
    rcases hd.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h2 x h0) hd.1
  simp only
  linarith

lemma strike_zero (s : S) : strike D π (fun _ => 0) s = 0 := by simp [strike]

lemma calm_mono {u v u' v' : S → ℝ} (hu : Nice u) (hv : Nice v) (hu' : Nice u') (hv' : Nice v') (s : S)
    (h1 : ∀ x, u (π.next s x false) ≤ u' (π.next s x false))
    (h2 : ∀ x, 0 < π.δ s x → v (π.next s x true) ≤ v' (π.next s x true)) :
    calm D π u v s ≤ calm D π u' v' s := by
  have := step_mono D π hu hv (Nice.const 0) hu' hv' (Nice.const 0) s (fun x => by simpa using h1 x) h2
  simpa [strike_zero] using this

lemma calm_zero (s : S) : calm D π (fun _ => 0) (fun _ => 0) s = 0 := by simp [calm]

lemma strike_mono {u u' : S → ℝ} (hu : Nice u) (hu' : Nice u') (s : S)
    (h : ∀ x, u (π.next s x false) ≤ u' (π.next s x false)) : strike D π u s ≤ strike D π u' s := by
  have := step_mono D π (Nice.const 0) (Nice.const 0) hu (Nice.const 0) (Nice.const 0) hu' s
    (fun x => by simpa using mul_le_mul_of_nonneg_left (h x) (D.nonneg x)) (fun _ _ => le_rfl)
  simpa [calm_zero] using this

lemma nice_calm {u v : S → ℝ} (hu : Nice u) (hv : Nice v) : Nice (calm D π u v) := by
  have hp := D.prob
  obtain ⟨m, M, h⟩ := hu; obtain ⟨m', M', h'⟩ := hv
  constructor
  · have hm : Measurable fun p : S × Ω => (1 - π.δ p.1 p.2) * u (π.next p.1 p.2 false) +
        π.δ p.1 p.2 * v (π.next p.1 p.2 true) :=
      ((measurable_const.sub π.δ_meas).mul (m.comp (π.next_meas _))).add
        (π.δ_meas.mul (m'.comp (π.next_meas _)))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := D.μ)).measurable
  · refine ⟨max M M', fun s => ?_⟩
    have h1 := calm_mono D π ⟨m, M, h⟩ ⟨m', M', h'⟩ (Nice.const (max M M')) (Nice.const (max M M')) s
      (fun x => ((le_abs_self _).trans (h _)).trans (le_max_left _ _))
      (fun x _ => ((le_abs_self _).trans (h' _)).trans (le_max_right _ _))
    have h2 := calm_mono D π (Nice.const (-max M M')) (Nice.const (-max M M')) ⟨m, M, h⟩ ⟨m', M', h'⟩ s
      (fun x => by have := (abs_le.1 ((h (π.next s x false)).trans (le_max_left M M'))).1; exact this)
      (fun x _ => by have := (abs_le.1 ((h' (π.next s x true)).trans (le_max_right M M'))).1; exact this)
    have hc : ∀ c : ℝ, calm D π (fun _ => c) (fun _ => c) s = c := fun c => by
      unfold calm
      rw [integral_congr_ae (g := fun _ => c) (Filter.Eventually.of_forall fun x => by simp only; ring)]
      simp
    rw [hc] at h1 h2
    exact abs_le.2 ⟨h2, h1⟩

lemma calm_const (c : ℝ) (s : S) : calm D π (fun _ => c) (fun _ => c) s = c := by
  have := D.prob
  unfold calm
  rw [integral_congr_ae (g := fun _ => c) (Filter.Eventually.of_forall fun x => by simp only; ring)]
  simp

/-- probability that a strike is not checked -/
lemma strike_one (s : S) : strike D π (fun _ => 1) s = 1 - ∫ x, D.L x * π.δ s x ∂D.μ := by
  have i1 : Integrable D.L D.μ := integrable_of_bdd D D.meas (1/R.κ) fun x => by
    rw [abs_of_nonneg (D.nonneg x)]; exact L_le D x
  have i2 : Integrable (fun x => D.L x * π.δ s x) D.μ :=
    (int_δ D π s).bdd_mul (c := 1/R.κ) D.meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (D.nonneg x)]; exact L_le D x)
  have e1 : (1:ℝ) - ∫ x, D.L x * π.δ s x ∂D.μ = ∫ x, (D.L x - D.L x * π.δ s x) ∂D.μ := by
    rw [integral_sub i1 i2, D.mass]
  rw [e1]
  unfold strike
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only; ring

lemma strike_one_mem (s : S) : strike D π (fun _ => 1) s ∈ Icc (0:ℝ) 1 := by
  rw [strike_one]
  have h0 : 0 ≤ ∫ x, D.L x * π.δ s x ∂D.μ := integral_nonneg fun x => mul_nonneg (D.nonneg x) (π.δ_mem s x).1
  have h1 := (D.sound _ (δ_meas' π s) (π.δ_mem s)).trans (R.le_one _ (rate_mem D π s))
  exact ⟨by linarith, by linarith⟩

lemma strike_smul_one (c : ℝ) (s : S) : strike D π (fun _ => c) s = c * strike D π (fun _ => 1) s := by
  have := strike_lin D π (Nice.const (S := S) 0) 0 c s
  simpa using this

lemma nice_strike {u : S → ℝ} (hu : Nice u) : Nice (strike D π u) := by
  have hp := D.prob
  obtain ⟨m, M, h⟩ := hu
  constructor
  · have hm : Measurable fun p : S × Ω => D.L p.2 * ((1 - π.δ p.1 p.2) * u (π.next p.1 p.2 false)) :=
      (D.meas.comp measurable_snd).mul ((measurable_const.sub π.δ_meas).mul (m.comp (π.next_meas _)))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := D.μ)).measurable
  · refine ⟨|M|, fun s => ?_⟩
    have hM : ∀ s, |u s| ≤ |M| := fun s => (h s).trans (le_abs_self M)
    have h1 := strike_mono D π ⟨m, M, h⟩ (Nice.const (|M|)) s fun x => (abs_le.1 (hM _)).2
    have h2 := strike_mono D π (Nice.const (-|M|)) ⟨m, M, h⟩ s fun x => (abs_le.1 (hM _)).1
    rw [strike_smul_one] at h1 h2
    have h3 := strike_one_mem D π s
    have h4 := abs_nonneg M
    exact abs_le.2 ⟨by nlinarith [h3.1, h3.2], by nlinarith [h3.1, h3.2]⟩

lemma loss_zero (n : ℕ) (s : S) : loss D π e 0 n s = n + 1 := by rw [loss]
lemma loss_done (k : ℕ) (s : S) : loss D π e (k+1) 0 s = 0 := by rw [loss]
lemma loss_step (k n : ℕ) (s : S) : loss D π e (k+1) (n+1) s =
    max (strike D π (loss D π e k n) s) (calm D π (loss D π e (k+1) n) (loss D π e (k+1) (n-e)) s) := by
  rw [loss]

lemma nice_loss : ∀ k n, Nice (loss D π e k n)
  | 0, n => by
      have : loss D π e 0 n = fun _ => (n:ℝ) + 1 := funext fun s => loss_zero D π n s
      rw [this]; exact Nice.const _
  | k+1, 0 => by
      have : loss D π e (k+1) 0 = fun _ => 0 := funext fun s => loss_done D π k s
      rw [this]; exact Nice.const _
  | k+1, n+1 => by
      have : loss D π e (k+1) (n+1) = fun s => _ := funext fun s => loss_step D π k n s
      rw [this]
      exact (nice_strike D π (nice_loss k n)).sup (nice_calm D π (nice_loss (k+1) n) (nice_loss (k+1) (n-e)))
termination_by k n => (k, n)
decreasing_by all_goals simp_wf; omega

lemma loss_nonneg : ∀ k n s, 0 ≤ loss D π e k n s
  | 0, n, s => by rw [loss_zero]; positivity
  | k+1, 0, s => by rw [loss_done]
  | k+1, n+1, s => by
      rw [loss_step]
      refine le_max_of_le_left ?_
      have := strike_mono D π (Nice.const 0) (nice_loss (e := e) D π k n) s fun x => loss_nonneg k n _
      rwa [strike_zero] at this

/-- expected number of checks on calm steps -/
noncomputable def checks (e : ℕ) : ℕ → S → ℝ
  | 0, _ => 0
  | n+1, s => calm D π (checks e n) (fun s => checks e (n-e) s + 1) s
termination_by n => n
decreasing_by all_goals omega

lemma checks_zero (s : S) : checks D π e 0 s = 0 := by rw [checks]
lemma checks_step (n : ℕ) (s : S) :
    checks D π e (n+1) s = calm D π (checks D π e n) (fun s => checks D π e (n-e) s + 1) s := by rw [checks]

lemma nice_checks : ∀ n, Nice (checks D π e n)
  | 0 => by
      have : checks D π e 0 = fun _ => 0 := funext fun s => checks_zero D π s
      rw [this]; exact Nice.const _
  | n+1 => by
      have : checks D π e (n+1) = _ := funext fun s => checks_step D π n s
      rw [this]
      exact nice_calm D π (nice_checks n) ((nice_checks (n-e)).add (Nice.const 1))
termination_by n => n
decreasing_by all_goals omega

lemma checks_nonneg : ∀ n s, 0 ≤ checks D π e n s
  | 0, s => by rw [checks_zero]
  | n+1, s => by
      rw [checks_step]
      have := calm_mono D π (Nice.const 0) (Nice.const 0) (nice_checks (e := e) D π n)
        ((nice_checks (e := e) D π (n-e)).add (Nice.const 1)) s (fun x => checks_nonneg n _)
        (fun x _ => by have := checks_nonneg (n-e) (π.next s x true); linarith)
      rwa [calm_zero] at this
termination_by n => n
decreasing_by all_goals omega

/-- the hard budget bounds the expected number of checks -/
lemma checks_le_bud : ∀ n s, checks D π e n s ≤ π.bud s
  | 0, s => by rw [checks_zero]; positivity
  | n+1, s => by
      rw [checks_step]
      have := calm_mono D π (nice_checks (e := e) D π n) ((nice_checks (e := e) D π (n-e)).add (Nice.const 1))
        (Nice.const (π.bud s : ℝ)) (Nice.const (π.bud s : ℝ)) s
        (fun x => (checks_le_bud n _).trans (by exact_mod_cast π.keep s x))
        (fun x hx => by
          have h1 := checks_le_bud (n-e) (π.next s x true)
          have h2 : ((π.bud (π.next s x true) : ℝ)) + 1 ≤ π.bud s := by exact_mod_cast π.spend s x hx
          linarith)
      rwa [calm_const] at this
termination_by n => n
decreasing_by all_goals omega
end
end Silent
end PacingLaw
