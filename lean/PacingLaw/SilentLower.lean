import PacingLaw.Silent
/-! # Silent failures: the lower bound of Theorem 5
The adversary hides its `k` strikes at random places in a window of `w` unprotected steps. -/
open Set MeasureTheory

namespace PacingLaw

/-- a supporting line of the inverse ROC -/
lemma Roc.g_line (R : Roc) {y₀ : ℝ} (h0 : y₀ < 1) : ∃ σ, ∀ y ≤ 1, R.g y₀ + σ * (y - y₀) ≤ R.g y := by
  have hin : y₀ ∈ interior (Iic (1:ℝ)) := by rw [interior_Iic]; exact h0
  refine ⟨derivWithin R.g (Ioi y₀) y₀, fun y hy => ?_⟩
  rcases lt_trichotomy y y₀ with h | h | h
  · have h1 := (R.g_convex.slope_le_leftDeriv_of_mem_interior (mem_Iic.2 hy) hin h).trans
      (R.g_convex.leftDeriv_le_rightDeriv_of_mem_interior hin)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
    linarith
  · subst h; simp
  · have h1 := R.g_convex.rightDeriv_le_slope_of_mem_interior hin (mem_Iic.2 hy) h
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    linarith

namespace Silent
open Roc

/-- `j (j-1) / 2` -/
noncomputable def pairs (j : ℕ) : ℝ := j * (j - 1) / 2

lemma pairs_nonneg (j : ℕ) : 0 ≤ pairs j := by
  unfold pairs
  cases j with
  | zero => simp
  | succ j => push_cast; have : (0:ℝ) ≤ j := by positivity
              have : (0:ℝ) ≤ (j+1) * (j + 1 - 1) := by nlinarith
              linarith

/-- second-order bound on a power -/
lemma pow_two_terms {t l : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) : ∀ j : ℕ,
    (t+l)^(j+1) ≤ t^(j+1) + (j+1) * l * t^j + pairs (j+1) * l^2 * (t+l)^(j-1)
  | 0 => by simp [pairs]
  | 1 => by simp only [pairs]; norm_num; nlinarith
  | j+2 => by
      have ih := mul_le_mul_of_nonneg_right (pow_two_terms ht hl (j+1)) (add_nonneg ht hl)
      simp only [Nat.add_sub_cancel, Nat.add_succ_sub_one] at ih ⊢
      have h1 : t^(j+1) ≤ (t+l)^(j+1) := pow_le_pow_left₀ ht (by linarith) _
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((j:ℝ)+2) * l^2)
      have e1 : pairs (j+2+1) = pairs (j+1+1) + (j+2) := by unfold pairs; push_cast; ring
      have e2 : (t+l)^(j+2+1) = (t+l)^(j+1+1) * (t+l) := pow_succ _ _
      rw [e1, e2]
      refine ih.trans (le_of_sub_nonneg ?_)
      push_cast
      have e3 : (t+l)^(j+1) = (t+l)^j * (t+l) := pow_succ _ _
      rw [e3] at h2 ⊢
      ring_nf at h2 ⊢
      linarith

/-- tangent line of a power -/
lemma pow_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) : y^(j+1) + (j+1) * y^j * (x - y) ≤ x^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 : 0 ≤ (j+1) * y^j * (x-y)^2 := by positivity
    push_cast
    have e1 : x^(j+1+1) = x * x^(j+1) := pow_succ' _ _
    rw [e1]
    refine le_trans (le_of_sub_nonneg ?_) h1
    have e2 : x * (y^(j+1) + (j+1) * y^j * (x-y)) - (y^(j+1+1) + ((j:ℝ)+1+1) * y^(j+1) * (x-y)) =
      (j+1) * y^j * (x-y)^2 := by ring
    rw [e2]; exact h2

lemma pow_gap (i : ℕ) : ∀ n : ℕ, (i:ℝ)^(n+1) + n * (i:ℝ)^n ≤ i * ((i:ℝ)+1)^n
  | 0 => by simp
  | n+1 => by
      have h := mul_le_mul_of_nonneg_right (pow_gap i n) (by positivity : (0:ℝ) ≤ i + 1)
      have h2 : (0:ℝ) ≤ n * (i:ℝ)^n := by positivity
      push_cast
      ring_nf at h h2 ⊢
      linarith

section
variable {R : Roc} {e : ℕ} {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
  (D : Detector R Ω) (π : Policy Ω S)

/-- expected number of checks over the next `i` unprotected calm steps -/
noncomputable def wchecks : ℕ → S → ℝ
  | 0 => fun _ => 0
  | i+1 => calm D π (wchecks i) (fun s => wchecks i s + 1)

/-- expected sum, over the next `i` unprotected calm steps, of the likelihood ratio on unchecked steps -/
noncomputable def wsum : ℕ → S → ℝ
  | 0 => fun _ => 0
  | i+1 => fun s => calm D π (wsum i) (wsum i) s + strike D π (fun _ => 1) s

/-- sum over all sets of `j` of the next `i` unprotected steps of the probability that strikes there all succeed -/
noncomputable def burst : ℕ → ℕ → S → ℝ
  | 0, _ => fun _ => 1
  | _+1, 0 => fun _ => 0
  | j+1, i+1 => fun s => calm D π (burst (j+1) i) (burst (j+1) i) s + strike D π (burst j i) s

lemma nice_wchecks : ∀ i, Nice (wchecks D π i)
  | 0 => Nice.const 0
  | i+1 => nice_calm D π (nice_wchecks i) ((nice_wchecks i).add (Nice.const 1))
lemma nice_wsum : ∀ i, Nice (wsum D π i)
  | 0 => Nice.const 0
  | i+1 => (nice_calm D π (nice_wsum i) (nice_wsum i)).add (nice_strike D π (Nice.const 1))
lemma nice_burst : ∀ j i, Nice (burst D π j i)
  | 0, i => by
      have : burst D π 0 i = fun _ => 1 := by rw [burst]
      rw [this]; exact Nice.const 1
  | _+1, 0 => Nice.const 0
  | j+1, i+1 => (nice_calm D π (nice_burst (j+1) i) (nice_burst (j+1) i)).add (nice_strike D π (nice_burst j i))

lemma wchecks_nonneg : ∀ i s, 0 ≤ wchecks D π i s
  | 0, _ => le_rfl
  | i+1, s => by
      have := calm_mono D π (Nice.const 0) (Nice.const 0) (nice_wchecks D π i)
        ((nice_wchecks D π i).add (Nice.const 1)) s (fun x => wchecks_nonneg i _)
        (fun x _ => by have := wchecks_nonneg i (π.next s x true); linarith)
      rwa [calm_zero] at this

lemma wsum_mem : ∀ (i : ℕ) s, wsum D π i s ∈ Icc (0:ℝ) (i:ℝ)
  | 0, _ => by simp [wsum]
  | i+1, s => by
      have n := nice_wsum D π i
      have h1 := calm_mono D π (Nice.const 0) (Nice.const 0) n n s (fun x => (wsum_mem i _).1) (fun x _ => (wsum_mem i _).1)
      have h2 := calm_mono D π n n (Nice.const (i:ℝ)) (Nice.const (i:ℝ)) s (fun x => (wsum_mem i _).2) (fun x _ => (wsum_mem i _).2)
      rw [calm_const] at h1 h2
      have h3 := strike_one_mem D π s
      simp only [wsum]; push_cast
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

lemma calm_smul {u v : S → ℝ} (hu : Nice u) (hv : Nice v) (a : ℝ) (s : S) :
    calm D π (fun s => a * u s) (fun s => a * v s) s = a * calm D π u v s := by
  have := calm_lin D π hu hv (Nice.const 0) (Nice.const 0) a 0 0 0 s
  simpa using this

lemma strike_smul {u : S → ℝ} (hu : Nice u) (a : ℝ) (s : S) :
    strike D π (fun s => a * u s) s = a * strike D π u s := by
  have := strike_lin D π hu a 0 s
  simpa using this

/-- **hidden burst**: strikes at a uniformly random set of `j` of the next `i` unprotected steps all find the
clock at `p` or more, and cannot cost more than the worst case -/
lemma burst_le (p : ℕ) : ∀ i j n s, p + (e+1) * i ≤ n →
    p * burst D π j i s ≤ (i.choose j) * loss D π e j n s
  | i, 0, n, s, h => by
      have : (p:ℝ) ≤ n := by exact_mod_cast (Nat.le_add_right _ _).trans h
      simp only [burst, Nat.choose_zero_right, loss_zero]; push_cast; linarith
  | 0, j+1, n, s, _ => by simp [burst]
  | i+1, j+1, 0, s, h => by
      exfalso; rw [Nat.mul_add] at h; omega
  | i+1, j+1, n+1, s, h => by
      have hn : p + (e+1) * i ≤ n - e := by rw [Nat.mul_add] at h; omega
      have hb := nice_burst D π (j+1) i
      have hb' := nice_burst D π j i
      have l1 := nice_loss (e := e) D π (j+1) n
      have l2 := nice_loss (e := e) D π (j+1) (n-e)
      have l3 := nice_loss (e := e) D π j n
      have h1 := calm_mono D π (hb.smul p) (hb.smul p) (l1.smul (i.choose (j+1))) (l2.smul (i.choose (j+1))) s
        (fun x => burst_le p i (j+1) n _ (by omega)) (fun x _ => burst_le p i (j+1) (n-e) _ hn)
      have h2 := strike_mono D π (hb'.smul p) (l3.smul (i.choose j)) s fun x => burst_le p i j n _ (by omega)
      rw [calm_smul D π hb hb, calm_smul D π l1 l2] at h1
      rw [strike_smul D π hb', strike_smul D π l3] at h2
      rw [loss_step]
      set A := strike D π (loss D π e j n) s
      set C := calm D π (loss D π e (j+1) n) (loss D π e (j+1) (n-e)) s
      have h3 := mul_le_mul_of_nonneg_left (le_max_left A C) (by positivity : (0:ℝ) ≤ (i.choose j))
      have h4 := mul_le_mul_of_nonneg_left (le_max_right A C) (by positivity : (0:ℝ) ≤ (i.choose (j+1)))
      rw [Nat.choose_succ_succ]
      simp only [burst]; push_cast
      linarith

/-- the checks spent in a window bound the chance that strikes go unnoticed -/
lemma wchecks_ge {y₀ σ : ℝ} (hσ : ∀ y ≤ 1, R.g y₀ + σ * (y - y₀) ≤ R.g y) : ∀ i s,
    i * (R.g y₀ - σ * y₀) + σ * (i - wsum D π i s) ≤ wchecks D π i s
  | 0, _ => by simp [wsum, wchecks]
  | i+1, s => by
      have n1 := nice_wsum D π i
      have n2 := nice_wchecks D π i
      set a := i * (R.g y₀ - σ * y₀) + σ * i with ha
      have hp : ∀ s, -σ * wsum D π i s + 0 * wsum D π i s + a ≤ wchecks D π i s := fun s => by
        have := wchecks_ge hσ i s; rw [ha]; linarith
      have h1 := calm_mono D π (((n1.smul (-σ)).add (n1.smul 0)).add (Nice.const a))
        (((n1.smul (-σ)).add (n1.smul 0)).add (Nice.const (a+1))) n2 (n2.add (Nice.const 1)) s
        (fun x => hp _) (fun x _ => by have := hp (π.next s x true); linarith)
      rw [calm_lin D π n1 n1 n1 n1] at h1
      have h2 := strike_one D π s
      have h3 := D.sound _ (δ_meas' π s) (π.δ_mem s)
      set y := ∫ x, D.L x * π.δ s x ∂D.μ with hy
      have h4 : y ≤ 1 := by have := (strike_one_mem D π s).1; linarith
      have h5 : R.g y ≤ rate D π s := R.g_le (rate_mem D π s) h3
      have h6 := hσ y h4
      simp only [wsum, wchecks]
      rw [h2]; push_cast
      set q := rate D π s
      set X := calm D π (wsum D π i) (wsum D π i) s
      rw [ha] at h1
      linarith

/-- **Jensen with repeated strikes removed** -/
lemma burst_ge : ∀ i j s, wsum D π i s ^ j - pairs j * (1/R.κ)^(j-1) * (i:ℝ)^(j-1) ≤ j.factorial * burst D π j i s
  | i, 0, s => by simp [burst, pairs]
  | 0, j+1, s => by
      cases j with
      | zero => simp [burst, wsum, pairs]
      | succ j => simp [burst, wsum]
  | i+1, j+1, s => by
      have hκ := R.κ_pos
      have hκ1 : R.κ ≤ 1 := by have := R.lik 1 (right_mem_Icc.2 zero_le_one); rwa [R.one, mul_one] at this
      set K := 1/R.κ with hK
      have hK1 : 1 ≤ K := (one_le_div hκ).2 hκ1
      have hK0 : 0 ≤ K := by linarith
      have nX := nice_wsum D π i
      have nb := nice_burst D π (j+1) i
      have nb' := nice_burst D π j i
      set e1 := pairs (j+1) * K^j * (i:ℝ)^j with he1
      set e2 := pairs j * K^(j-1) * (i:ℝ)^(j-1) with he2
      set c := pairs (j+1) * K^j * ((i:ℝ)+1)^(j-1) with hc
      set μ := wsum D π (i+1) s with hμ
      have hμ0 : 0 ≤ μ := (wsum_mem D π (i+1) s).1
      have hμe : μ = calm D π (wsum D π i) (wsum D π i) s + strike D π (fun _ => 1) s := rfl
      have hp := pairs_nonneg (j+1)
      have hc0 : 0 ≤ c := by positivity
      have he20 : 0 ≤ e2 := by have := pairs_nonneg j; positivity
      -- induction hypothesis
      have h1 := calm_mono D π (((nX.pow (j+1)).add (Nice.const (-e1)))) ((nX.pow (j+1)).add (Nice.const (-e1)))
        (nb.smul ((j+1).factorial)) (nb.smul ((j+1).factorial)) s
        (fun x => by have := burst_ge i (j+1) (π.next s x false)
                     simp only [Nat.add_sub_cancel] at this; linarith)
        (fun x _ => by have := burst_ge i (j+1) (π.next s x true)
                       simp only [Nat.add_sub_cancel] at this; linarith)
      have h2 := strike_mono D π ((nX.pow j).add (Nice.const (-e2))) (nb'.smul (j.factorial)) s
        (fun x => by have := burst_ge i j (π.next s x false); linarith)
      rw [calm_smul D π nb nb] at h1
      rw [strike_smul D π nb'] at h2
      have l1 := calm_lin D π (nX.pow (j+1)) (nX.pow (j+1)) (Nice.const 0) (Nice.const 0) 1 0 (-e1) (-e1) s
      have l2 := strike_lin D π (nX.pow j) 1 (-e2) s
      simp only [one_mul, mul_zero, zero_mul, add_zero] at l1 l2
      rw [l1] at h1; rw [l2] at h2
      -- one step of the power
      have h3 := step_mono D π (u := fun s => (μ^(j+1) - (j+1) * μ^(j+1)) + (j+1) * μ^j * wsum D π i s)
        (v := fun s => (μ^(j+1) - (j+1) * μ^(j+1)) + (j+1) * μ^j * wsum D π i s)
        (w := fun _ => (j+1) * μ^j - c)
        (u' := fun s => wsum D π i s ^ (j+1)) (v' := fun s => wsum D π i s ^ (j+1))
        (w' := fun s => (j+1) * wsum D π i s ^ j)
        ((Nice.const _).add (nX.smul _)) ((Nice.const _).add (nX.smul _)) (Nice.const _)
        (nX.pow _) (nX.pow _) ((nX.pow j).smul _) s
        (fun x => by
          have ht := wsum_mem D π i (π.next s x false)
          set t := wsum D π i (π.next s x false)
          have hl := D.nonneg x
          have hlK : D.L x ≤ K := L_le D x
          set l := D.L x
          have a1 := pow_two_terms ht.1 hl j
          have a2 := pow_tangent (add_nonneg ht.1 hl) hμ0 j
          have a3 : pairs (j+1) * l^2 * (t+l)^(j-1) ≤ l * c := by
            rcases j with _ | j
            · simp [pairs, hc]
            · simp only [Nat.add_sub_cancel] at hc ⊢
              have b1 : t + l ≤ K * (i+1) := by
                have : (i:ℝ) ≤ K * i := le_mul_of_one_le_left (by positivity) hK1
                nlinarith [ht.2]
              have b2 : (t+l)^j ≤ (K*(i+1))^j := pow_le_pow_left₀ (add_nonneg ht.1 hl) b1 _
              have b3 : l^2 * (t+l)^j ≤ l * K * (K*(i+1))^j := by
                refine mul_le_mul (by nlinarith) b2 (pow_nonneg (add_nonneg ht.1 hl) _) (by positivity)
              have := mul_le_mul_of_nonneg_left b3 hp
              rw [hc]
              calc _ = pairs (j+1+1) * (l^2 * (t+l)^j) := by ring
                _ ≤ _ := this
                _ = _ := by rw [mul_pow, pow_succ]; ring
          have e3 : μ^(j+1) = μ^j * μ := pow_succ _ _
          rw [e3] at a2 ⊢
          linarith)
        (fun x _ => by
          have ht := wsum_mem D π i (π.next s x true)
          have a2 := pow_tangent ht.1 hμ0 j
          have e3 : μ^(j+1) = μ^j * μ := pow_succ _ _
          rw [e3] at a2 ⊢
          linarith)
      have l3 := calm_lin D π nX nX (Nice.const 0) (Nice.const 0) ((j+1) * μ^j) 0 (μ^(j+1) - (j+1) * μ^(j+1))
        (μ^(j+1) - (j+1) * μ^(j+1)) s
      have l4 := strike_lin D π (Nice.const (S := S) 0) 0 ((j+1) * μ^j - c) s
      have l5 := strike_smul D π (nX.pow j) ((j:ℝ)+1) s
      simp only [mul_zero, zero_mul, add_zero, zero_add] at l3 l4
      rw [show (fun s => (μ^(j+1) - (j+1) * μ^(j+1)) + (j+1) * μ^j * wsum D π i s) =
          fun s => (j+1) * μ^j * wsum D π i s + (μ^(j+1) - (j+1) * μ^(j+1)) from funext fun s => add_comm _ _] at h3
      rw [l3, l4, l5] at h3
      have hS := strike_one_mem D π s
      set S1 := strike D π (fun _ => 1) s
      set X := calm D π (wsum D π i) (wsum D π i) s
      set P1 := calm D π (fun s => wsum D π i s ^ (j+1)) (fun s => wsum D π i s ^ (j+1)) s
      set P2 := strike D π (fun s => wsum D π i s ^ j) s
      -- error terms
      have h4 : e1 + (j+1) * e2 + c ≤ pairs (j+1) * K^j * ((i:ℝ)+1)^j := by
        rcases j with _ | j
        · simp [he1, he2, hc, pairs]
        · simp only [Nat.add_sub_cancel] at hc he2
          have g := pow_gap i j
          have hj : ((j:ℝ)+1+1) * pairs (j+1) = pairs (j+1+1) * j := by unfold pairs; push_cast; ring
          have b1 : K^j * (i:ℝ)^j ≤ K^(j+1) * (i:ℝ)^j :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (Nat.le_succ j)) (by positivity)
          have b2 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ pairs (j+1+1) * j)
          have b3 := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ pairs (j+1+1) * K^(j+1))
          rw [he1, he2, hc]; push_cast
          have e4 : ((j:ℝ)+1+1) * (pairs (j+1) * K^j * (i:ℝ)^j) = pairs (j+1+1) * j * (K^j * (i:ℝ)^j) := by
            rw [← hj]; ring
          rw [e4]
          have e5 : ((i:ℝ)+1)^(j+1) = ((i:ℝ)+1)^j * i + ((i:ℝ)+1)^j := by ring
          rw [e5]
          ring_nf at b2 b3 ⊢
          linarith
      have h5 : c * S1 ≤ c := mul_le_of_le_one_right hc0 hS.2
      have h6 : e2 * S1 ≤ e2 := mul_le_of_le_one_right he20 hS.2
      have hj0 : (0:ℝ) ≤ (j:ℝ)+1 := by positivity
      have h7 := mul_le_mul_of_nonneg_left h6 hj0
      have h8 := mul_le_mul_of_nonneg_left h2 hj0
      have e6 : μ^(j+1) = μ^j * μ := pow_succ _ _
      have e7 : (j+1) * μ^j * X + (j+1) * μ^j * S1 = (j+1) * μ^(j+1) := by rw [e6, hμe]; ring
      simp only [burst, Nat.add_sub_cancel]
      rw [Nat.factorial_succ] at h1 ⊢
      push_cast at h1 ⊢
      set B1 := calm D π (burst D π (j+1) i) (burst D π (j+1) i) s
      set B2 := strike D π (burst D π j i) s
      linarith

/-- **potential**: a linear lower bound on the remaining checks survives a window of `i` calm steps -/
lemma window {k w N : ℕ} (hw : 0 < w) {c₀ a σ : ℝ} (hσ : 0 ≤ σ)
    (H : ∀ m < N, ∀ s, c₀ + a * m - σ * loss D π e (k+1) m s ≤ checks D π e m s) :
    ∀ i n s, (e+1) * i ≤ n → n + w ≤ N + i →
      c₀ + a * (n - i - e * wchecks D π i s) - σ * loss D π e (k+1) n s + wchecks D π i s ≤ checks D π e n s
  | 0, n, s, _, h => by
      have := H n (by omega) s
      simpa [wchecks] using this
  | i+1, 0, s, h, _ => by exfalso; rw [Nat.mul_add] at h; omega
  | i+1, n+1, s, h, h' => by
      have hn : (e+1) * i ≤ n - e := by rw [Nat.mul_add] at h; omega
      have hen : e ≤ n := by rw [Nat.mul_add] at h; omega
      have nc := nice_wchecks D π i
      have l1 := nice_loss (e := e) D π (k+1) n
      have l2 := nice_loss (e := e) D π (k+1) (n-e)
      set A := c₀ + a * (n - i) with hA
      have p1 : ∀ s, (1 - a*e) * wchecks D π i s + (-σ) * loss D π e (k+1) n s + A ≤ checks D π e n s := fun s => by
        have := window hw hσ H i n s (by omega) (by omega)
        rw [hA]; linarith
      have p2 : ∀ s, (1 - a*e) * wchecks D π i s + (-σ) * loss D π e (k+1) (n-e) s + (A - a*e) ≤
          checks D π e (n-e) s := fun s => by
        have := window hw hσ H i (n-e) s hn (by omega)
        rw [Nat.cast_sub hen] at this
        rw [hA]; linarith
      have h1 := calm_mono D π (((nc.smul (1-a*e)).add (l1.smul (-σ))).add (Nice.const A))
        (((nc.smul (1-a*e)).add (l2.smul (-σ))).add (Nice.const (A - a*e + 1)))
        (nice_checks (e := e) D π n) ((nice_checks (e := e) D π (n-e)).add (Nice.const 1)) s
        (fun x => p1 _) (fun x _ => by have := p2 (π.next s x true); linarith)
      rw [calm_lin D π nc nc l1 l2, ← checks_step] at h1
      have h2 := calm_lin D π nc nc nc nc 1 0 0 1 s
      simp only [one_mul, zero_mul, add_zero] at h2
      have h3 := mul_le_mul_of_nonneg_left (le_max_right (strike D π (loss D π e k n) s)
        (calm D π (loss D π e (k+1) n) (loss D π e (k+1) (n-e)) s)) hσ
      rw [← loss_step] at h3
      simp only [wchecks]
      rw [h2]; push_cast
      set q := rate D π s
      set X := calm D π (wchecks D π i) (wchecks D π i) s
      rw [hA] at h1
      linarith

/-- **the silent law bounds the budget from below** (window length `w`) -/
lemma budget_ge {k w T : ℕ} (hw : 0 < w) (hT : 0 < T) : ∀ n ≤ T, ∀ s,
    sbeta R e (k+1) ((n:ℝ) - (e+1) * w)
      (loss D π e (k+1) n s + ((k:ℝ)+1)^2 / (2 * R.κ^k * w) * T) ≤ checks D π e n s := by
  have hκ := R.κ_pos
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  set ε := ((k:ℝ)+1)^2 / (2 * R.κ^k * w) with hε
  have hε0 : 0 < ε := by positivity
  have hεT : 0 < ε * T := by positivity
  have hv : ∀ n s, 0 < loss D π e (k+1) n s + ε * T := fun n s => by
    have := loss_nonneg (e := e) D π (k+1) n s; linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hnT s
  rcases le_or_gt n ((e+1) * w) with hn | hn
  · rw [sbeta_zero (hv n s)]
    · exact checks_nonneg D π n s
    · have : (n:ℝ) ≤ (e+1) * w := by exact_mod_cast hn
      linarith [hv n s]
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt hn
  set p' := p + 1 with hp'
  have hpn : n = p' + (e+1) * w := by omega
  have hpr : (n:ℝ) - (e+1) * w = p' := by rw [hpn]; push_cast; ring
  have hp0 : (0:ℝ) < p' := by positivity
  have hpT : (p':ℝ) ≤ T := by exact_mod_cast (by omega : p' ≤ T)
  rw [hpr]
  set v := loss D π e (k+1) n s + ε * T with hvdef
  have hv0 : 0 < v := hv n s
  rcases le_or_gt (p':ℝ) v with hpv | hpv
  · rw [sbeta_zero hv0 hpv]; exact checks_nonneg D π n s
  -- the burst
  set X := wsum D π w s with hX
  have hX0 : 0 ≤ X := (wsum_mem D π w s).1
  have b1 := burst_le (e := e) D π p' w (k+1) n s (by omega)
  have b2 := burst_ge D π w (k+1) s
  have hK : (1/R.κ)^k = 1 / R.κ^k := by rw [one_div, inv_pow, one_div]
  simp only [Nat.add_sub_cancel] at b2
  have hch : ((k+1).factorial : ℝ) * (w.choose (k+1)) ≤ (w:ℝ)^(k+1) := by
    have := Nat.descFactorial_le_pow w (k+1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have hl := loss_nonneg (e := e) D π (k+1) n s
  have b3 : p' * (X^(k+1) - pairs (k+1) * (1/R.κ)^k * (w:ℝ)^k) ≤ (w:ℝ)^(k+1) * loss D π e (k+1) n s := by
    have c1 := mul_le_mul_of_nonneg_left b2 hp0.le
    have c2 := mul_le_mul_of_nonneg_left b1 (by positivity : (0:ℝ) ≤ (k+1).factorial)
    have c3 := mul_le_mul_of_nonneg_right hch hl
    linarith
  have hpairs : pairs (k+1) * (1/R.κ)^k * (w:ℝ)^k ≤ (w:ℝ)^(k+1) * ε := by
    have : (w:ℝ)^(k+1) * ε = ((k:ℝ)+1)^2/2 * (1/R.κ)^k * (w:ℝ)^k := by
      rw [hε, hK, pow_succ]; field_simp
    rw [this]
    have h0 : pairs (k+1) ≤ ((k:ℝ)+1)^2/2 := by
      unfold pairs; push_cast; have : (0:ℝ) ≤ k := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ (1/R.κ)^k * (w:ℝ)^k)
    linarith
  have b4 : p' * X^(k+1) ≤ (w:ℝ)^(k+1) * v := by
    have c1 := mul_le_mul_of_nonneg_left hpairs hp0.le
    have c2 := mul_le_mul_of_nonneg_left hpT (by positivity : 0 ≤ (w:ℝ)^(k+1) * ε)
    rw [hvdef]; linarith
  -- the check rate it forces
  set u := (p':ℝ)/v with hu
  have hu1 : 1 < u := (one_lt_div hv0).2 hpv
  set z := u ^ (-(1/((k+1 : ℕ):ℝ))) with hz
  have hz0 : 0 < z := Real.rpow_pos_of_pos (by linarith) _
  have hzk : z^(k+1) = u⁻¹ := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have : -(1/((k+1 : ℕ):ℝ)) * ((k+1 : ℕ):ℝ) = -1 := by
      have : (((k+1 : ℕ):ℝ)) ≠ 0 := by positivity
      field_simp
    rw [this, Real.rpow_neg_one]
  have hsh : sh R e (k+1) u = R.G e (1 - z) := by unfold sh; rw [max_eq_right hu1.le]
  have hXz : X ≤ w * z := by
    refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) (by positivity) ?_
    rw [mul_pow, hzk, hu, inv_div]
    rw [mul_div_assoc', le_div_iff₀ hp0, mul_comm]; exact b4
  have hz1 : z ≤ 1 := by
    have := (sarg_mem (k := k+1) u).1; rw [max_eq_right hu1.le] at this; linarith
  obtain ⟨σ₀, hσ₀⟩ := R.g_line (by linarith : 1 - z < 1)
  have hσ₀0 : 0 ≤ σ₀ := by
    by_contra hc; push Not at hc
    have h1 := hσ₀ 0 zero_le_one
    rcases hz1.eq_or_lt with h | h
    · -- `z = 1` is excluded because `u > 1`
      rw [h, one_pow] at hzk
      have := inv_lt_one_of_one_lt₀ hu1; linarith
    · rw [R.g_zero] at h1
      have h2 := R.g_nonneg (by linarith : 1 - z ≤ 1)
      nlinarith
  set c := wchecks D π w s with hcdef
  have hc0 : 0 ≤ c := wchecks_nonneg D π w s
  have hrate : R.g (1-z) ≤ c / w := by
    rw [le_div_iff₀ hw']
    have h1 := wchecks_ge D π hσ₀ w s
    have h2 := mul_le_mul_of_nonneg_left hXz hσ₀0
    linarith
  have hburn := G_inv (R := R) (e := e) (by linarith : 1 - z ≤ 1) hrate
  rw [← hsh] at hburn
  set a := sh R e (k+1) u with ha
  have hburn' : a * (w + e * c) ≤ c := by
    have := mul_le_mul_of_nonneg_left hburn hw'.le
    have e1 : (w:ℝ) * (c / w * (1 - e * a)) = c * (1 - e * a) := by field_simp
    rw [e1] at this; linarith
  -- the window
  set σ := u * a - sH R e (k+1) u with hσ
  have hσ0 : 0 ≤ σ := sub_nonneg.2 (sH_le u)
  have hwin := window (e := e) D π (k := k) (N := n) hw
    (c₀ := sbeta R e (k+1) p' v - a * ((e+1) * w) - a * p' - σ * (ε * T - v)) (a := a) hσ0
    (fun m hm s' => by
      have h1 := ih m hm (by omega) s'
      have h2 := sbeta_plane (R := R) (e := e) (k := k+1) (n := p') (n' := (m:ℝ) - (e+1) * w) hv0 (hv m s')
      rw [← hu, ← ha, ← hσ] at h2
      linarith) w n s (by omega) le_rfl
  rw [← hcdef] at hwin
  have e2 : (n:ℝ) = p' + (e+1) * w := by linarith
  rw [e2] at hwin
  have e3 : σ * v = σ * (loss D π e (k+1) n s + ε * T) := by rw [hvdef]
  linarith

/-- **Theorem 5, lower bound**, with the paper's constant `2d + k²/(2κ^m)` -/
theorem lower {ζ : ℝ → ℝ} {k : ℕ} (hζ : IsSilent R e (k+1) ζ) {T B : ℕ} (hT : 0 < T) {s : S} (hB : π.bud s ≤ B) :
    T * ζ (B/T) - (2 * (e+1) + ((k:ℝ)+1)^2 / (2 * R.κ^k)) * √T ≤ loss D π e (k+1) T s := by
  have hκ := R.κ_pos
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hs : 0 < √(T:ℝ) := Real.sqrt_pos.2 hT'
  have hs1 : 1 ≤ √(T:ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hT)
  set w := ⌈√(T:ℝ)⌉₊ with hw
  have hw0 : 0 < w := Nat.ceil_pos.2 hs
  have hw1 : √(T:ℝ) ≤ w := Nat.le_ceil _
  have hw2 : (w:ℝ) ≤ 2 * √T := by have := Nat.ceil_lt_add_one hs.le; linarith
  have hw' : (0:ℝ) < w := by exact_mod_cast hw0
  have h1 := budget_ge (e := e) D π (k := k) hw0 hT T le_rfl s
  set E := ((k:ℝ)+1)^2 / (2 * R.κ^k * w) * T with hE
  have hE0 : 0 < E := by positivity
  have hl := loss_nonneg (e := e) D π (k+1) T s
  have h2 := sbeta_shift (R := R) (e := e) (k := k+1) (n := (T:ℝ) - (e+1)*w)
    (v := loss D π e (k+1) T s + E) (x := (e+1)*w) (by linarith) (by positivity)
  rw [sub_add_cancel] at h2
  have h3 : sbeta R e (k+1) T (loss D π e (k+1) T s + E + (e+1)*w) ≤ B :=
    (h2.trans h1).trans ((checks_le_bud D π T s).trans (by exact_mod_cast hB))
  have h4 := (hζ.le_iff_scaled (Nat.succ_pos k) hT' (by positivity) (by positivity)).2 h3
  have h5 : E ≤ ((k:ℝ)+1)^2 / (2 * R.κ^k) * √T := by
    have e1 : E = ((k:ℝ)+1)^2 / (2 * R.κ^k) * (T / w) := by rw [hE]; field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ hw']
    calc (T:ℝ) = √T * √T := (Real.mul_self_sqrt hT'.le).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hw1 hs.le
  have h6 : ((e:ℝ)+1) * w ≤ (e+1) * (2 * √T) := mul_le_mul_of_nonneg_left hw2 (by positivity)
  linarith
end
end Silent
end PacingLaw
