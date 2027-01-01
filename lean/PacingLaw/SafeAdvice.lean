import PacingLaw.Game
/-! # Proposition 4: following any advice safely (stated for every protection radius) -/
open Set

namespace PacingLaw

/-- check rates that keep the cap `w` in state `(k+1, n+1, b+1)` -/
def Safe (R : Roc) (e : ℕ) (ℓ : ℕ → ℝ) (k n b : ℕ) (w : ℝ) : Set ℝ :=
  {q | q ∈ Icc (0:ℝ) 1 ∧ (1 - R.f q) * val R e ℓ k n (b+1) ≤ w ∧
    (1-q) * val R e ℓ (k+1) n (b+1) + q * val R e ℓ (k+1) (n-e) b ≤ w}

section
variable {R : Roc} {e : ℕ} {ℓ : ℕ → ℝ}

/-- `q` can start a strategy with worst-case loss at most `w` iff it is safe -/
theorem safe_iff (hℓ : ∀ n, 0 ≤ ℓ n) (k n b : ℕ) (w q : ℝ) :
    (∃ (a : ℝ) (s : Strat e k n (b+1)) (u : Strat e (k+1) n (b+1)) (c : Strat e (k+1) (n-e) b),
      (Strat.step q a s u c).Valid R ∧ (Strat.step q a s u c).loss ℓ ≤ w) ↔ q ∈ Safe R e ℓ k n b w := by
  constructor
  · rintro ⟨a, s, u, c, ⟨hq, ha, hs, hu, hc⟩, h⟩
    simp only [Strat.loss, max_le_iff] at h
    refine ⟨hq, le_trans ?_ h.1, le_trans ?_ h.2⟩
    · exact mul_le_mul (by linarith [ha.2]) (val_le_loss hℓ s hs) (val_nonneg hℓ _ _ _)
        (by linarith [ha.2, R.le_one q hq])
    · exact add_le_add (mul_le_mul_of_nonneg_left (val_le_loss hℓ u hu) (sub_nonneg.2 hq.2))
        (mul_le_mul_of_nonneg_left (val_le_loss hℓ c hc) hq.1)
  · rintro ⟨hq, h1, h2⟩
    obtain ⟨s, hs, es⟩ := exists_optimal (R := R) (ℓ := ℓ) (e := e) k n (b+1)
    obtain ⟨u, hu, eu⟩ := exists_optimal (R := R) (ℓ := ℓ) (e := e) (k+1) n (b+1)
    obtain ⟨c, hc, ec⟩ := exists_optimal (R := R) (ℓ := ℓ) (e := e) (k+1) (n-e) b
    refine ⟨R.f q, s, u, c, ⟨hq, ⟨R.nonneg hq, le_rfl⟩, hs, hu, hc⟩, ?_⟩
    simp only [Strat.loss, max_le_iff, es, eu, ec]; exact ⟨h1, h2⟩

/-- the safe rates are not empty as soon as the cap is attainable -/
theorem safe_nonempty {k n b : ℕ} {w : ℝ} (hw : val R e ℓ (k+1) (n+1) (b+1) ≤ w) :
    (Safe R e ℓ k n b w).Nonempty := by
  obtain ⟨q, hq, h⟩ := val_attained (R := R) (e := e) (ℓ := ℓ) k n b
  rw [h, max_le_iff] at hw
  exact ⟨q, hq, hw⟩

/-- they form an interval -/
theorem safe_convex (hℓ : ∀ n, 0 ≤ ℓ n) (k n b : ℕ) (w : ℝ) : Convex ℝ (Safe R e ℓ k n b w) := by
  rintro x ⟨hx, h1, h2⟩ y ⟨hy, h3, h4⟩ s t hs ht hst
  refine ⟨(convex_Icc 0 1) hx hy hs ht hst, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right (R.concave.2 hx hy hs ht hst) (val_nonneg (R := R) (e := e) hℓ k n (b+1))
    have := mul_le_mul_of_nonneg_left h1 hs
    have := mul_le_mul_of_nonneg_left h3 ht
    simp only [smul_eq_mul] at *
    have ht' : t = 1 - s := by linarith
    subst ht'; nlinarith
  · have := mul_le_mul_of_nonneg_left h2 hs
    have := mul_le_mul_of_nonneg_left h4 ht
    simp only [smul_eq_mul]
    have ht' : t = 1 - s := by linarith
    subst ht'; nlinarith

/-- follow any rule, passing the unused part of the cap on -/
noncomputable def follow (R : Roc) (e : ℕ) (ℓ : ℕ → ℝ) (rule : ℕ → ℕ → ℕ → ℝ → ℝ) :
    ∀ k n b, ℝ → Strat e k n b
  | 0, n, b, _ => .lost n b
  | k+1, 0, b, _ => .done k b
  | k+1, n+1, 0, w => .broke (follow R e ℓ rule k n 0 w) (follow R e ℓ rule (k+1) n 0 w)
  | k+1, n+1, b+1, w =>
      let q := rule k n b w
      let slack := w - ((1-q) * val R e ℓ (k+1) n (b+1) + q * val R e ℓ (k+1) (n-e) b)
      .step q (R.f q)
        (follow R e ℓ rule k n (b+1) (max (val R e ℓ k n (b+1)) (w / (1 - R.f q))))
        (follow R e ℓ rule (k+1) n (b+1) (val R e ℓ (k+1) n (b+1) + slack))
        (follow R e ℓ rule (k+1) (n-e) b (val R e ℓ (k+1) (n-e) b + slack))
termination_by k n _ => (k, n)
decreasing_by all_goals simp_wf; omega

/-- **Proposition 4.**  Whatever the advice, if every rate is taken from the safe interval the worst-case
loss never exceeds the initial cap. -/
theorem follow_safe (hℓ : ∀ n, 0 ≤ ℓ n) (rule : ℕ → ℕ → ℕ → ℝ → ℝ)
    (hr : ∀ k n b w, val R e ℓ (k+1) (n+1) (b+1) ≤ w → rule k n b w ∈ Safe R e ℓ k n b w) :
    ∀ k n b w, val R e ℓ k n b ≤ w →
      (follow R e ℓ rule k n b w).Valid R ∧ (follow R e ℓ rule k n b w).loss ℓ ≤ w
  | 0, n, b, w, h => by rw [follow]; exact ⟨trivial, by simpa [Strat.loss] using h⟩
  | k+1, 0, b, w, h => by rw [follow]; exact ⟨trivial, by simpa [Strat.loss] using h⟩
  | k+1, n+1, 0, w, h => by
      rw [val_broke, max_le_iff] at h
      have h1 := follow_safe hℓ rule hr k n 0 w h.1
      have h2 := follow_safe hℓ rule hr (k+1) n 0 w h.2
      rw [follow]; exact ⟨⟨h1.1, h2.1⟩, max_le h1.2 h2.2⟩
  | k+1, n+1, b+1, w, h => by
      obtain ⟨hq, s1, s2⟩ := hr k n b w h
      rw [follow]
      set q := rule k n b w
      have h1 := follow_safe hℓ rule hr k n (b+1) (max (val R e ℓ k n (b+1)) (w / (1 - R.f q))) (le_max_left _ _)
      have h2 := follow_safe hℓ rule hr (k+1) n (b+1)
        (val R e ℓ (k+1) n (b+1) + (w - ((1-q) * val R e ℓ (k+1) n (b+1) + q * val R e ℓ (k+1) (n-e) b)))
        (by linarith)
      have h3 := follow_safe hℓ rule hr (k+1) (n-e) b
        (val R e ℓ (k+1) (n-e) b + (w - ((1-q) * val R e ℓ (k+1) n (b+1) + q * val R e ℓ (k+1) (n-e) b)))
        (by linarith)
      refine ⟨⟨hq, ⟨R.nonneg hq, le_rfl⟩, h1.1, h2.1, h3.1⟩, max_le ?_ ?_⟩
      · have hf := sub_nonneg.2 (R.le_one q hq)
        refine (mul_le_mul_of_nonneg_left h1.2 hf).trans ?_
        rcases hf.eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]; exact (val_nonneg hℓ _ _ _).trans h
        · rw [mul_max_of_nonneg _ _ hf, mul_div_cancel₀ _ h0.ne']; exact max_le s1 le_rfl
      · have := mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.2 hq.2)
        have := mul_le_mul_of_nonneg_left h3.2 hq.1
        nlinarith
termination_by k n _ => (k, n)
decreasing_by all_goals simp_wf; omega
end
end PacingLaw
