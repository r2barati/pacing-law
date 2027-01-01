import Mathlib
/-! # Dependent rounding
Any marginals `c_j ∈ [0,1]`, `j < J`, are the inclusion probabilities of a finite mixture of subsets of
`{0, …, J-1}`, each of size `⌊Σ c⌋` or `⌊Σ c⌋ + 1` (systematic sampling). This is what lets a randomised
schedule meet a hard budget. -/
open Finset

namespace PacingLaw
namespace Rounding

/-- a function splits over three disjoint size classes, the third carrying nothing -/
lemma split_sizes {supp : Finset (Finset ℕ)} {G : Finset ℕ → ℝ} {F : ℕ}
    (hw : ∀ S ∈ supp, G S ≠ 0 → S.card = F ∨ S.card = F+1) :
    ∑ S ∈ supp, G S = ∑ S ∈ supp with S.card = F, G S + ∑ S ∈ supp with S.card = F+1, G S := by
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  by_cases h1 : S.card = F
  · rw [if_pos h1, if_neg (by omega), add_zero]
  · by_cases h2 : S.card = F+1
    · rw [if_neg h1, if_pos h2, zero_add]
    · rw [if_neg h1, if_neg h2, add_zero]
      by_contra hc; rcases hw S hS hc with h | h <;> contradiction

/-- summing over the old sets and their extensions by `J` -/
lemma sum_extend {supp : Finset (Finset ℕ)} {J : ℕ} (hJ : ∀ S ∈ supp, J ∉ S) (G : Finset ℕ → ℝ) :
    ∑ S ∈ supp ∪ supp.image (insert J), G S = ∑ S ∈ supp, (G S + G (insert J S)) := by
  have hdisj : Disjoint supp (supp.image (insert J)) := by
    rw [disjoint_left]; intro S hS hS'
    obtain ⟨S₀, -, rfl⟩ := mem_image.1 hS'
    exact hJ _ hS (mem_insert_self J S₀)
  rw [sum_union hdisj, sum_image, ← sum_add_distrib]
  intro S hS S' hS' h
  have := congrArg (fun X => X.erase J) h
  simpa [erase_insert (hJ S hS), erase_insert (hJ S' hS')] using this

set_option maxHeartbeats 1000000 in
/-- **dependent rounding** -/
theorem exists_mixture (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1) : ∀ J : ℕ, ∃ F : ℕ,
    (F:ℝ) ≤ ∑ j ∈ range J, c j ∧ ∑ j ∈ range J, c j ≤ F + 1 ∧
    ∃ (supp : Finset (Finset ℕ)) (w : Finset ℕ → ℝ), (∀ S ∈ supp, 0 ≤ w S) ∧ ∑ S ∈ supp, w S = 1 ∧
      (∀ S ∈ supp, S ⊆ range J) ∧ (∀ j < J, ∑ S ∈ supp with j ∈ S, w S = c j) ∧
      (∀ S ∈ supp, w S ≠ 0 → S.card = F ∨ S.card = F+1) ∧
      ∑ S ∈ supp with S.card = F+1, w S = ∑ j ∈ range J, c j - F
  | 0 => ⟨0, by simp, by simp, {∅}, fun _ => 1, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | J+1 => by
      obtain ⟨F, hF0, hF1, supp, w, w0, wt, wsub, wmarg, wcard, wmass⟩ := exists_mixture c hc J
      set s := ∑ j ∈ range J, c j with hs
      set f := s - F with hf
      set a := c J with ha
      have hJ : ∀ S ∈ supp, J ∉ S := fun S hS h => by simpa using wsub S hS h
      have hlow : ∑ S ∈ supp with S.card = F, w S = 1 - f := by
        have := split_sizes wcard; rw [wt, wmass] at this; rw [hf]; linarith
      have ha0 := (hc J).1
      have ha1 := (hc J).2
      have hs' : ∑ j ∈ range (J+1), c j = s + a := sum_range_succ c J
      rw [hs']
      -- selection probabilities by size class
      obtain ⟨F', pl, ph, hpl0, hpl1, hph0, hph1, hF'0, hF'1, hsel, hcase⟩ : ∃ (F' : ℕ) (pl ph : ℝ),
          0 ≤ pl ∧ pl ≤ 1 ∧ 0 ≤ ph ∧ ph ≤ 1 ∧ (F':ℝ) ≤ s + a ∧ s + a ≤ F' + 1 ∧
          pl * (1-f) + ph * f = a ∧
          ((F' = F ∧ ph = 0 ∧ f + pl * (1-f) = s + a - F') ∨ (F' = F+1 ∧ pl = 1 ∧ ph * f = s + a - F')) := by
        rcases le_or_gt a (1-f) with h1 | h1
        · refine ⟨F, a/(1-f), 0, div_nonneg ha0 (by linarith), ?_, le_rfl, zero_le_one, by linarith,
            by linarith, ?_, Or.inl ⟨rfl, rfl, ?_⟩⟩
          · rcases (sub_nonneg.2 (by linarith : f ≤ 1)).eq_or_lt with h2 | h2
            · rw [← h2, div_zero]; exact zero_le_one
            · exact (div_le_one h2).2 h1
          all_goals
            rcases (sub_nonneg.2 (by linarith : f ≤ 1)).eq_or_lt with h2 | h2
            · have : a = 0 := by linarith
              rw [← h2, div_zero, this]; ring_nf
              try exact hf
            · rw [div_mul_cancel₀ _ h2.ne']; rw [hf]; ring
        · have hf0 : 0 < f := by linarith
          refine ⟨F+1, 1, (a - (1-f))/f, zero_le_one, le_rfl, div_nonneg (by linarith) hf0.le,
            (div_le_one hf0).2 (by linarith), by push_cast; linarith, by push_cast; linarith, ?_,
            Or.inr ⟨rfl, rfl, ?_⟩⟩
          · rw [div_mul_cancel₀ _ hf0.ne']; ring
          · rw [div_mul_cancel₀ _ hf0.ne']; push_cast; rw [hf]; ring
      set p : Finset ℕ → ℝ := fun S => if S.card = F then pl else ph with hp
      have hp0 : ∀ S, 0 ≤ p S := fun S => by simp only [hp]; split_ifs <;> assumption
      have hp1 : ∀ S, p S ≤ 1 := fun S => by simp only [hp]; split_ifs <;> assumption
      set w' : Finset ℕ → ℝ := fun S' =>
        if J ∈ S' then w (S'.erase J) * p (S'.erase J) else w S' * (1 - p S') with hw'
      have wo : ∀ S ∈ supp, w' S = w S * (1 - p S) := fun S hS => by simp only [hw']; rw [if_neg (hJ S hS)]
      have wn : ∀ S ∈ supp, w' (insert J S) = w S * p S := fun S hS => by
        simp only [hw']; rw [if_pos (mem_insert_self J S), erase_insert (hJ S hS)]
      have hsum : ∀ G : Finset ℕ → ℝ, ∑ S ∈ supp ∪ supp.image (insert J), G S =
          ∑ S ∈ supp, (G S + G (insert J S)) := sum_extend hJ
      have hcardI : ∀ S ∈ supp, (insert J S).card = S.card + 1 := fun S hS => card_insert_of_notMem (hJ S hS)
      -- the mass selected
      have hsel' : ∑ S ∈ supp, w S * p S = a := by
        have hz : ∀ S ∈ supp, w S * p S ≠ 0 → S.card = F ∨ S.card = F+1 := fun S hS h =>
          wcard S hS (left_ne_zero_of_mul h)
        rw [split_sizes hz]
        have e1 : ∑ S ∈ supp with S.card = F, w S * p S = pl * (1-f) := by
          rw [← hlow, mul_sum]
          refine sum_congr rfl fun S hS => ?_
          have : p S = pl := by simp [hp, (mem_filter.1 hS).2]
          rw [this]; ring
        have e2 : ∑ S ∈ supp with S.card = F+1, w S * p S = ph * f := by
          rw [← wmass, mul_sum]
          refine sum_congr rfl fun S hS => ?_
          have : p S = ph := by simp [hp, (mem_filter.1 hS).2]
          rw [this]; ring
        rw [e1, e2, ← hsel]
      refine ⟨F', hF'0, hF'1, supp ∪ supp.image (insert J), w', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro S' hS'
        rcases mem_union.1 hS' with h | h
        · rw [wo S' h]; exact mul_nonneg (w0 S' h) (sub_nonneg.2 (hp1 _))
        · obtain ⟨S, hS, rfl⟩ := mem_image.1 h
          rw [wn S hS]; exact mul_nonneg (w0 S hS) (hp0 _)
      · rw [hsum, ← wt]
        refine sum_congr rfl fun S hS => ?_
        rw [wo S hS, wn S hS]; ring
      · intro S' hS'
        rcases mem_union.1 hS' with h | h
        · exact (wsub S' h).trans (fun x hx => by simp only [mem_range] at hx ⊢; omega)
        · obtain ⟨S, hS, rfl⟩ := mem_image.1 h
          refine insert_subset (by simp) ((wsub S hS).trans (fun x hx => by simp only [mem_range] at hx ⊢; omega))
      · intro j hj
        rw [sum_filter, hsum]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · rw [← wmarg j hj, sum_filter]
          refine sum_congr rfl fun S hS => ?_
          by_cases h : j ∈ S
          · have h' : j ∈ insert J S := mem_insert_of_mem h
            simp only [if_pos h, if_pos h', wo S hS, wn S hS]; ring
          · have h' : j ∉ insert J S := by simp [h, hj.ne]
            simp only [if_neg h, if_neg h', add_zero]
        · rw [hj, ← ha, ← hsel']
          refine sum_congr rfl fun S hS => ?_
          simp only [if_neg (hJ S hS), if_pos (mem_insert_self J S), wn S hS, zero_add]
      · intro S' hS' hne
        rcases mem_union.1 hS' with h | h
        · rw [wo S' h] at hne
          have h1 := wcard S' h (left_ne_zero_of_mul hne)
          rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, hpl, -⟩
          · exact h1
          · rcases h1 with h1 | h1
            · exfalso; apply hne; simp [hp, h1, hpl]
            · exact Or.inl h1
        · obtain ⟨S, hS, rfl⟩ := mem_image.1 h
          rw [wn S hS] at hne
          have h1 := wcard S hS (left_ne_zero_of_mul hne)
          rw [hcardI S hS]
          rcases hcase with ⟨rfl, hph, -⟩ | ⟨rfl, -, -⟩
          · rcases h1 with h1 | h1
            · exact Or.inr (by omega)
            · exfalso; apply hne
              have : S.card ≠ F' := by omega
              simp [hp, this, hph]
          · rcases h1 with h1 | h1
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
      · rw [sum_filter, hsum]
        rcases hcase with ⟨rfl, hph, hm⟩ | ⟨rfl, hpl, hm⟩
        · calc ∑ S ∈ supp, ((if (S.card = F' + 1) then w' S else 0) +
                (if ((insert J S).card = F' + 1) then w' (insert J S) else 0))
              = ∑ S ∈ supp, ((if S.card = F' + 1 then w S else 0) + pl * (if S.card = F' then w S else 0)) := by
                refine sum_congr rfl fun S hS => ?_
                rw [wo S hS, wn S hS, hcardI S hS]
                by_cases h1 : S.card = F'
                · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos h1]
                  simp [hp, h1]; ring
                · by_cases h2 : S.card = F' + 1
                  · rw [if_pos h2, if_neg (by omega), if_pos h2, if_neg h1]
                    simp [hp, h1, hph]
                  · rw [if_neg h2, if_neg (by omega), if_neg h2, if_neg h1]; ring
            _ = ∑ S ∈ supp with S.card = F' + 1, w S + pl * ∑ S ∈ supp with S.card = F', w S := by
                rw [sum_add_distrib, ← mul_sum, sum_filter, sum_filter]
            _ = f + pl * (1-f) := by rw [wmass, hlow]
            _ = s + a - F' := hm
        · calc ∑ S ∈ supp, ((if (S.card = F + 1 + 1) then w' S else 0) +
                (if ((insert J S).card = F + 1 + 1) then w' (insert J S) else 0))
              = ∑ S ∈ supp, ph * (if S.card = F + 1 then w S else 0) := by
                refine sum_congr rfl fun S hS => ?_
                rw [wo S hS, wn S hS, hcardI S hS]
                by_cases h2 : S.card = F + 1
                · have c1 : ¬ (S.card = F + 1 + 1) := by omega
                  have c2 : S.card + 1 = F + 1 + 1 := by omega
                  have c3 : ¬ (S.card = F) := by omega
                  simp only [if_neg c1, if_pos c2, if_pos h2, hp, if_neg c3]; ring
                · have c2 : ¬ (S.card + 1 = F + 1 + 1) := by omega
                  simp only [if_neg c2, if_neg h2, add_zero, mul_zero]
                  by_cases c1 : S.card = F + 1 + 1
                  · have : w S = 0 := by
                      by_contra hc; rcases wcard S hS hc with h | h <;> omega
                    simp only [if_pos c1, this, zero_mul]
                  · simp only [if_neg c1]
            _ = ph * ∑ S ∈ supp with S.card = F + 1, w S := by rw [sum_filter, mul_sum]
            _ = ph * f := by rw [wmass]
            _ = s + a - ((F+1 : ℕ):ℝ) := hm

end Rounding
end PacingLaw
