import PacingLaw.Game
/-! # Proposition 1 (constant loss) and the `√T` gap of Theorem 2 -/
open Set

namespace PacingLaw

/-- no detector: `f q = q` -/
noncomputable def noDetector : Roc where
  f := id
  concave := concaveOn_id (convex_Icc 0 1)
  zero := rfl
  one := rfl
  le_one := fun _ h => h.2
  κ := 1
  κ_pos := one_pos
  lik := fun q _ => by simp

/-- a rate that equalises striking and waiting is optimal, and the only one if both branches are strict -/
lemma equalise {k n b : ℕ} {ℓ : ℕ → ℝ} (hℓ : ∀ n, 0 ≤ ℓ n) {p v : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (h1 : (1-p) * val noDetector 0 ℓ k n (b+1) = v)
    (h2 : (1-p) * val noDetector 0 ℓ (k+1) n (b+1) + p * val noDetector 0 ℓ (k+1) n b = v)
    (h3 : val noDetector 0 ℓ (k+1) n (b+1) ≤ val noDetector 0 ℓ (k+1) n b) :
    val noDetector 0 ℓ (k+1) (n+1) (b+1) = v ∧
    (0 < val noDetector 0 ℓ k n (b+1) → val noDetector 0 ℓ (k+1) n (b+1) < val noDetector 0 ℓ (k+1) n b →
      ∀ q ∈ Icc (0:ℝ) 1, (max ((1-q) * val noDetector 0 ℓ k n (b+1))
        ((1-q) * val noDetector 0 ℓ (k+1) n (b+1) + q * val noDetector 0 ℓ (k+1) n b) = v ↔ q = p)) := by
  have hA := val_nonneg (R := noDetector) (e := 0) hℓ k n (b+1)
  constructor
  · refine le_antisymm ?_ ?_
    · refine (val_step_le hℓ k n b hp).trans (max_le h1.le h2.le)
    · obtain ⟨q, hq, h⟩ := val_attained (R := noDetector) (e := 0) (ℓ := ℓ) k n b
      rw [h]
      simp only [noDetector, id, Nat.sub_zero] at *
      rcases le_total q p with hqp | hqp
      · exact le_max_of_le_left (by rw [← h1]; exact mul_le_mul_of_nonneg_right (by linarith) hA)
      · exact le_max_of_le_right (by nlinarith)
  · intro hA' hW q hq
    refine ⟨fun h => ?_, fun h => by rw [h, h1, h2, max_self]⟩
    rcases lt_trichotomy q p with hqp | hqp | hqp
    · have := le_max_left ((1-q) * val noDetector 0 ℓ k n (b+1))
        ((1-q) * val noDetector 0 ℓ (k+1) n (b+1) + q * val noDetector 0 ℓ (k+1) n b)
      nlinarith
    · exact hqp
    · have := le_max_right ((1-q) * val noDetector 0 ℓ k n (b+1))
        ((1-q) * val noDetector 0 ℓ (k+1) n (b+1) + q * val noDetector 0 ℓ (k+1) n b)
      nlinarith

lemma choose_ratio {p n b : ℕ} (hp : p < n) (hb : b + 1 ≤ n) :
    ((p.choose (b+1) : ℝ) / n.choose (b+1) ≤ p.choose b / n.choose b) ∧
    (b ≤ p → (p.choose (b+1) : ℝ) / n.choose (b+1) < p.choose b / n.choose b) := by
  have c1 : (0:ℝ) < n.choose (b+1) := by exact_mod_cast Nat.choose_pos hb
  have c0 : (0:ℝ) < n.choose b := by exact_mod_cast Nat.choose_pos (by omega)
  have e1 : (p.choose (b+1) : ℝ) * (b+1) = p.choose b * ((p - b : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq p b
  have e2 : (n.choose (b+1) : ℝ) * (b+1) = n.choose b * ((n - b : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n b
  have hb0 : (0:ℝ) < b + 1 := by positivity
  have hle : ((p - b : ℕ) : ℝ) < ((n - b : ℕ) : ℝ) := by exact_mod_cast (by omega : p - b < n - b)
  have hp0 : (0:ℝ) ≤ p.choose b := by positivity
  have key : (p.choose b * n.choose (b+1) - p.choose (b+1) * n.choose b : ℝ) * (b+1)
      = p.choose b * n.choose b * (((n - b : ℕ) : ℝ) - ((p - b : ℕ) : ℝ)) := by
    linear_combination (p.choose b : ℝ) * e2 - (n.choose b : ℝ) * e1
  constructor
  · rw [div_le_div_iff₀ c1 c0]
    have : 0 ≤ (p.choose b * n.choose (b+1) - p.choose (b+1) * n.choose b : ℝ) * (b+1) := by
      rw [key]; exact mul_nonneg (by positivity) (by linarith)
    linarith [nonneg_of_mul_nonneg_left this hb0]
  · intro h
    have hp1 : (0:ℝ) < p.choose b := by exact_mod_cast Nat.choose_pos h
    rw [div_lt_div_iff₀ c1 c0]
    have : 0 < (p.choose b * n.choose (b+1) - p.choose (b+1) * n.choose b : ℝ) * (b+1) := by
      rw [key]; exact mul_pos (by positivity) (by linarith)
    linarith [pos_of_mul_pos_left this hb0.le]

/-- **Proposition 1**, value: `V_m(n,b) = C(n-m-1,b)/C(n,b)` for `n > m` (and `0` for `n ≤ m`),
together with the optimal check rate `b/n`, the same at every buffer level. -/
theorem constant_loss : ∀ m n b,
    val noDetector 0 (fun _ => 1) (m+1) n b = if n ≤ m then 0 else ((n-m-1).choose b : ℝ) / n.choose b
  | m, 0, b => by simp
  | 0, n+1, 0 => by
      rw [val_broke, constant_loss 0 n 0]; simp only [Nat.choose_zero_right]; split_ifs <;> first | omega | simp
  | m+1, n+1, 0 => by
      rw [val_broke, constant_loss m n 0, constant_loss (m+1) n 0]
      simp only [Nat.choose_zero_right, Nat.cast_one, div_one, Nat.add_le_add_iff_right]
      by_cases h : n ≤ m
      · simp [h, (by omega : n ≤ m+1)]
      · by_cases h' : n ≤ m+1 <;> simp [h, h']
  | m, n+1, b+1 => by
      have h1 : ∀ n : ℕ, (0:ℝ) ≤ (fun _ => (1:ℝ)) n := fun _ => zero_le_one
      by_cases hb : n ≤ b
      · -- enough budget to check every step
        have h0 : val noDetector 0 (fun _ => 1) (m+1) n b = 0 := by
          rw [constant_loss m n b]
          split_ifs with h
          · rfl
          · rw [Nat.choose_eq_zero_of_lt (by omega : n - m - 1 < b)]; simp
        have hle := val_step_le (R := noDetector) (e := 0) h1 m n b (right_mem_Icc.2 zero_le_one)
        simp only [noDetector, id, sub_self, zero_mul, Nat.sub_zero, one_mul, zero_add] at hle h0
        rw [h0, max_self] at hle
        have hz := le_antisymm hle (val_nonneg (R := noDetector) (e := 0) h1 (m+1) (n+1) (b+1))
        rw [show val noDetector 0 (fun _ => 1) (m+1) (n+1) (b+1) = 0 from hz]
        split_ifs with h
        · rfl
        · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 - m - 1 < b + 1)]; simp
      · push Not at hb
        exact ((constant_loss_step m n b hb (constant_loss m n (b+1)) (constant_loss m n b) (by
          match m with
          | 0 => simp [(Nat.choose_pos (by omega : b + 1 ≤ n)).ne']
          | m+1 =>
            rw [constant_loss m n (b+1)]
            simp only [Nat.lt_succ_iff, Nat.sub_sub])).1)
where
  constant_loss_step (m n b : ℕ) (hb : b < n)
      (w0 : val noDetector 0 (fun _ => 1) (m+1) n (b+1) =
        if n ≤ m then 0 else ((n-m-1).choose (b+1) : ℝ) / n.choose (b+1))
      (w1 : val noDetector 0 (fun _ => 1) (m+1) n b = if n ≤ m then 0 else ((n-m-1).choose b : ℝ) / n.choose b)
      (hs : val noDetector 0 (fun _ => 1) m n (b+1) =
        if n < m then 0 else ((n-m).choose (b+1) : ℝ) / n.choose (b+1)) :
      val noDetector 0 (fun _ => 1) (m+1) (n+1) (b+1) =
        (if n+1 ≤ m then 0 else ((n+1-m-1).choose (b+1) : ℝ) / (n+1).choose (b+1)) ∧
      (b + 1 < n + 1 - m → ∀ q ∈ Icc (0:ℝ) 1, (max ((1-q) * val noDetector 0 (fun _ => 1) m n (b+1))
        ((1-q) * val noDetector 0 (fun _ => 1) (m+1) n (b+1) + q * val noDetector 0 (fun _ => 1) (m+1) n b)
          = val noDetector 0 (fun _ => 1) (m+1) (n+1) (b+1) ↔ q = ((b+1:ℕ):ℝ) / ((n+1:ℕ):ℝ))) := by
    have c1 : (0:ℝ) < n.choose (b+1) := by exact_mod_cast Nat.choose_pos hb
    have c0 : (0:ℝ) < n.choose b := by exact_mod_cast Nat.choose_pos hb.le
    have c2 : (0:ℝ) < (n+1).choose (b+1) := by exact_mod_cast Nat.choose_pos (by omega)
    have e1 : ((n:ℝ)+1) * n.choose b = (n+1).choose (b+1) * (b+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n b
    have e2 : ((n+1).choose (b+1) : ℝ) = n.choose b + n.choose (b+1) := by
      exact_mod_cast Nat.choose_succ_succ n b
    have hn : (0:ℝ) < n + 1 := by positivity
    have hbn : (b:ℝ) + 1 ≤ n := by exact_mod_cast hb
    have p1 : ((b+1:ℕ):ℝ) / ((n+1:ℕ):ℝ) = n.choose b / (n+1).choose (b+1) := by
      push_cast; rw [div_eq_div_iff hn.ne' c2.ne']; linarith
    have p2 : 1 - ((b+1:ℕ):ℝ) / ((n+1:ℕ):ℝ) = n.choose (b+1) / (n+1).choose (b+1) := by
      rw [p1, eq_div_iff c2.ne', sub_mul, div_mul_cancel₀ _ c2.ne']; linarith
    have hp : ((b+1:ℕ):ℝ) / ((n+1:ℕ):ℝ) ∈ Icc (0:ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]; push_cast; linarith
    have key := equalise (k := m) (n := n) (b := b) (ℓ := fun _ => (1:ℝ))
      (v := if n+1 ≤ m then 0 else ((n+1-m-1).choose (b+1) : ℝ) / (n+1).choose (b+1))
      (fun _ => zero_le_one) hp ?_ ?_ ?_
    · refine ⟨key.1, fun hlt q hq => ?_⟩
      rw [key.1]
      refine key.2 ?_ ?_ q hq
      · rw [hs, ite_eq_right (by omega)]
        have : (0:ℝ) < (n-m).choose (b+1) := by exact_mod_cast Nat.choose_pos (by omega)
        positivity
      · rw [w0, w1, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact (choose_ratio (by omega) hb).2 (by omega)
    · rw [hs, p2]
      by_cases h : n < m
      · simp [h, (by omega : n + 1 ≤ m)]
      · rw [ite_eq_right h, ite_eq_right (by omega), (by omega : n + 1 - m - 1 = n - m)]
        field_simp
    · rw [w0, w1, p2, p1]
      by_cases h : n ≤ m
      · by_cases h' : n + 1 ≤ m
        · simp [h, h']
        · simp [h, h', (by omega : n + 1 - m - 1 = 0)]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by omega), (by omega : n + 1 - m - 1 = (n - m - 1) + 1)]
        have : (((n-m-1)+1).choose (b+1) : ℝ) = (n-m-1).choose b + (n-m-1).choose (b+1) := by
          exact_mod_cast Nat.choose_succ_succ _ _
        rw [this]; field_simp; ring
    · rw [w0, w1]
      by_cases h : n ≤ m
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right h]; exact (choose_ratio (by omega) hb).1

/-- **Proposition 1**, policy: with `n+1` steps and `b+1` checks left, `b + 1 < (n + 1) - m`, the only optimal
check rate is `(b+1)/(n+1)`, whatever the buffer `m`. -/
theorem constant_loss_rate (m n b : ℕ) (h : b + 1 < n + 1 - m) :
    ∀ q ∈ Icc (0:ℝ) 1, (max ((1-q) * val noDetector 0 (fun _ => 1) m n (b+1))
        ((1-q) * val noDetector 0 (fun _ => 1) (m+1) n (b+1) + q * val noDetector 0 (fun _ => 1) (m+1) n b)
          = val noDetector 0 (fun _ => 1) (m+1) (n+1) (b+1) ↔ q = ((b+1:ℕ):ℝ) / ((n+1:ℕ):ℝ)) :=
  (constant_loss.constant_loss_step m n b (by omega) (constant_loss m n (b+1)) (constant_loss m n b) (by
    match m with
    | 0 => simp [(Nat.choose_pos (by omega : b + 1 ≤ n)).ne']
    | m+1 =>
      rw [constant_loss m n (b+1)]
      simp only [Nat.lt_succ_iff, Nat.sub_sub])).2 h

/-- one check: `V_0(T,1) ≥ T - √T` -/
theorem one_check (n : ℕ) : (n:ℝ) - √n ≤ val noDetector 0 (fun n => (n:ℝ)) 1 n 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨q, hq, h⟩ := val_attained (R := noDetector) (e := 0) (ℓ := fun n => (n:ℝ)) 0 n 0
    rw [show (1:ℕ) = 0 + 1 from rfl, h]
    have hnb := val_no_budget (R := noDetector) (e := 0) 0 n
    simp only [zero_add, Nat.sub_zero, noDetector, id, val_zero] at *
    rw [hnb]
    push_cast
    set s := √((n:ℝ)+1)
    set r := √(n:ℝ)
    have hs : s * s = n + 1 := Real.mul_self_sqrt (by positivity)
    have hr : r * r = n := Real.mul_self_sqrt (by positivity)
    have hrs : r ≤ s := Real.sqrt_le_sqrt (by linarith)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hs1 : 1 ≤ s := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by have : (0:ℝ) ≤ n := by positivity
                                                        linarith)
    rcases le_total (q * s) 1 with hqs | hqs
    · refine le_max_of_le_left ?_
      nlinarith [mul_le_mul_of_nonneg_right hqs (by linarith : 0 ≤ s)]
    · refine le_max_of_le_right ?_
      have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hq.2)
      have h2 : r * (1 - q) ≤ s - 1 := by
        have : s * (1 - q) ≤ s - 1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hrs (sub_nonneg.2 hq.2)]
      nlinarith

/-- **Theorem 2**, the `Ω(√T)` gap: if `x = φ₀(1/T)`, i.e. `1 - x + x ln x = 1/T`, the value exceeds the
law's prediction `T x` by at least `(√2 - 1)√T - 2`. -/
theorem sqrt_gap {T : ℕ} (hT : 0 < T) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (h : 1 - x + x * Real.log x = 1 / T) :
    (√2 - 1) * √T - 2 ≤ val noDetector 0 (fun n => (n:ℝ)) 1 T 1 - T * x := by
  have h1 := one_check T
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  -- `ln x ≤ (1-4x+3x²)/(2x²)`
  have hlog : x * Real.log x ≤ (1-x)^2/(2*x) - (1-x) := by
    have ht : 0 ≤ 1/x - 1 := by rw [sub_nonneg, le_div_iff₀ hx]; linarith
    have := Real.le_log_one_add_of_nonneg ht
    rw [show 1 + (1/x - 1) = x⁻¹ by ring, Real.log_inv] at this
    have e : 2 * (1/x - 1) / (1/x - 1 + 2) = 2*(1-x)/(1+x) := by field_simp; ring
    rw [e] at this
    have h2 : x * Real.log x ≤ -(x * (2*(1-x)/(1+x))) := by nlinarith
    refine h2.trans ?_
    rw [← sub_nonneg]
    have : (1-x)^2/(2*x) - (1-x) - -(x * (2*(1-x)/(1+x))) = (1-x)^3/(2*x*(1+x)) := by field_simp; ring
    rw [this]; exact div_nonneg (pow_nonneg (by linarith) 3) (by positivity)
  have hp : 2 * x ≤ T * (1-x)^2 := by
    have : 1/(T:ℝ) ≤ (1-x)^2/(2*x) := by linarith
    rw [div_le_div_iff₀ hT' (by positivity)] at this; linarith
  set r := √(T:ℝ) with hr
  set c := √(2:ℝ) with hc
  have hrr : r * r = T := Real.mul_self_sqrt hT'.le
  have hcc : c * c = 2 := Real.mul_self_sqrt (by norm_num)
  have hr0 : 0 < r := Real.sqrt_pos.2 hT'
  have hc0 : 0 < c := Real.sqrt_pos.2 (by norm_num)
  -- `T(1-x) ≥ √(2T) - 2`
  have key : c * r - 2 ≤ T * (1-x) := by
    by_contra hcon
    push Not at hcon
    have hy : 0 ≤ r * (1-x) := mul_nonneg hr0.le (by linarith)
    set y := r * (1-x) with hyd
    have e1 : T * (1-x) = r * y := by rw [← hrr]; ring
    have e2 : T * (1-x)^2 = y*y := by rw [← hrr]; ring
    rw [e1] at hcon
    rw [e2] at hp
    -- r*y < c*r - 2,  y² ≥ 2x = 2 - 2y/r
    have e3 : r * x = r - y := by rw [hyd]; ring
    have h5 : 2 * (r - y) ≤ r * (y*y) := by nlinarith [mul_le_mul_of_nonneg_left hp hr0.le]
    have h6 : r*(y*y) ≤ (c*r-2)*y := by nlinarith
    nlinarith [mul_nonneg hy hc0.le, mul_pos hr0 hc0]
  nlinarith
end PacingLaw
