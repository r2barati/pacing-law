import PacingLaw.Corollary
import PacingLaw.Rounding
/-! # Theorem 4: oblivious hazards (`m = 0`, no detector)
The hazard fixes its strike time before play, without seeing the budget or the checks.  With no detector the
defender learns nothing before the strike, so a defender is a random check schedule: finitely many
schedules with probabilities (any private randomisation induces such a mixture).  A strike at a random
time averages the losses at fixed times, so the worst case is over fixed times.

Steps are counted from the start, `t = 0, …, T-1`; a strike at `t` has `T - t` steps left. -/
open Set Finset

namespace PacingLaw
namespace Oblivious

/-- a schedule: the steps at which a check starts.  At most `B` checks, and none starts inside the `d`
steps protected by an earlier one -/
def Feasible (T B d : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ range T ∧ S.card ≤ B ∧ ∀ s ∈ S, ∀ s' ∈ S, s < s' → s + d ≤ s'

/-- step `t` is protected by a check of `S`, which protects `d` steps including its own -/
def Covered (d : ℕ) (S : Finset ℕ) (t : ℕ) : Prop := ∃ s ∈ S, s ≤ t ∧ t < s + d

/-- a random schedule: schedule `sched i` with probability `w i` -/
structure Mixed (T B d : ℕ) where
  ι : Type
  idx : Finset ι
  w : ι → ℝ
  sched : ι → Finset ℕ
  nonneg : ∀ i ∈ idx, 0 ≤ w i
  total : ∑ i ∈ idx, w i = 1
  feasible : ∀ i ∈ idx, Feasible T B d (sched i)

open Classical in
/-- probability that step `t` is unprotected -/
noncomputable def Mixed.miss {T B d : ℕ} (μ : Mixed T B d) (t : ℕ) : ℝ :=
  ∑ i ∈ μ.idx with ¬ Covered d (μ.sched i) t, μ.w i

/-- `W_d(T,B)`: the least worst-case expected loss over random schedules -/
noncomputable def W (T B d : ℕ) : ℝ :=
  sInf {v | ∃ μ : Mixed T B d, ∀ t < T, ((T:ℝ) - t) * μ.miss t ≤ v}

/-- the ramp `(1 - v/u)₊`, written to be monotone also at `u = 0` -/
noncomputable def ramp (v u : ℝ) : ℝ := if u ≤ v then 0 else 1 - v/u

lemma ramp_nonneg {v : ℝ} (hv : 0 ≤ v) (u : ℝ) : 0 ≤ ramp v u := by
  unfold ramp; split_ifs with h
  · exact le_rfl
  · push Not at h; rw [sub_nonneg, div_le_one (hv.trans_lt h)]; exact h.le

lemma ramp_mono {v : ℝ} (hv : 0 ≤ v) : Monotone (ramp v) := by
  intro a b hab
  unfold ramp
  split_ifs with h1 h2 h2
  · exact le_rfl
  · push Not at h2; rw [sub_nonneg, div_le_one (hv.trans_lt h2)]; exact h2.le
  · exact absurd (hab.trans h2) h1
  · push Not at h1 h2
    have := div_le_div_of_nonneg_left hv (hv.trans_lt h1) hab
    linarith

/-- `∫₀^T (1 - v/u)₊ du = T ψ(v/T)` -/
lemma integral_ramp {v T : ℝ} (hv : 0 < v) (hvT : v ≤ T) :
    ∫ u in (0:ℝ)..T, ramp v u = T * (1 - v/T + v/T * Real.log (v/T)) := by
  have hT : 0 < T := hv.trans_le hvT
  have i1 : IntervalIntegrable (ramp v) MeasureTheory.volume 0 v :=
    (ramp_mono hv.le).intervalIntegrable
  have i2 : IntervalIntegrable (ramp v) MeasureTheory.volume v T :=
    (ramp_mono hv.le).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have h1 : ∫ u in (0:ℝ)..v, ramp v u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun u hu => by
      rw [uIcc_of_le hv.le] at hu; simp [ramp, hu.2])]
    simp
  have h2 : ∫ u in v..T, ramp v u = ∫ u in v..T, (1 - v * u⁻¹) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hvT] at hu
    unfold ramp
    split_ifs with h
    · have : u = v := le_antisymm h hu.1
      rw [this, mul_inv_cancel₀ hv.ne', sub_self]
    · rw [div_eq_mul_inv]
  have hc : ContinuousOn (fun u : ℝ => v * u⁻¹) (uIcc v T) := by
    refine continuousOn_const.mul (continuousOn_inv₀.mono fun u hu => ?_)
    rw [uIcc_of_le hvT] at hu; exact (hv.trans_le hu.1).ne'
  rw [h1, h2, zero_add, intervalIntegral.integral_sub intervalIntegrable_const hc.intervalIntegrable,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_inv_of_pos hv hT,
    smul_eq_mul, mul_one, Real.log_div hT.ne' hv.ne', Real.log_div hv.ne' hT.ne']
  field_simp; ring

section
variable {φ : ℕ → ℝ → ℝ}

lemma rbar_noDetector : noDetector.rbar 0 = 1 := by
  have := (noDetector.g_mem le_rfl)
  have h1 : noDetector.g 1 = 1 := le_antisymm this.1.2 this.2
  unfold Roc.rbar Roc.G; rw [h1]; simp

/-- `ψ(φ₀(x)) = x` on `[0,1)` -/
lemma psi_phi (h : IsLaw noDetector 0 φ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    1 - φ 1 x + φ 1 x * Real.log (φ 1 x) = x := by
  have hr : x ∈ Ico 0 (noDetector.rbar 0) := ⟨hx, by rw [rbar_noDetector]; exact hx1⟩
  set y := φ 1 x with hy
  have hy0 : 0 < y := (h.step 0).pos x hr
  have hy1 : y ≤ 1 := by
    have := (h.step 0).anti (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx; rwa [(h.step 0).zero] at this
  have h2 := no_detector_closed_form h hy0 hy1
  have h3 : 0 ≤ 1 - y + y * Real.log y := by
    have := Real.one_sub_inv_le_log_of_pos hy0
    have := mul_le_mul_of_nonneg_left this hy0.le
    rw [mul_sub, mul_inv_cancel₀ hy0.ne'] at this; linarith
  have h4 : 1 - y + y * Real.log y < 1 := by
    have := mul_nonpos_of_nonneg_of_nonpos hy0.le (Real.log_nonpos hy0.le hy1); linarith
  exact (h.step 0).strictAnti.injOn ⟨h3, by rw [rbar_noDetector]; exact h4⟩ hr (h2.trans hy)

open Classical in
/-- a schedule protects at most `d` steps per check -/
lemma covered_card (T d : ℕ) (S : Finset ℕ) :
    ((range T).filter (fun t => Covered d S t)).card ≤ d * S.card := by
  calc ((range T).filter (fun t => Covered d S t)).card ≤ (S.biUnion fun s => Finset.Ico s (s+d)).card := by
        refine card_le_card fun t ht => ?_
        obtain ⟨s, hs, h1, h2⟩ := (mem_filter.1 ht).2
        exact mem_biUnion.2 ⟨s, hs, Finset.mem_Ico.2 ⟨h1, h2⟩⟩
    _ ≤ ∑ s ∈ S, (Finset.Ico s (s+d)).card := card_biUnion_le
    _ = d * S.card := by simp [mul_comm]

open Classical in
/-- **Theorem 4, lower bound**: `W_d(T,B) ≥ T φ₀(Bd/T)` -/
theorem lower (h : IsLaw noDetector 0 φ) {T B d : ℕ} (hT : 0 < T) {v : ℝ} (μ : Mixed T B d)
    (hv : ∀ t < T, ((T:ℝ) - t) * μ.miss t ≤ v) : T * φ 1 (B*d/T) ≤ v := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  set cov : ℕ → ℝ := fun t => ∑ i ∈ μ.idx with Covered d (μ.sched i) t, μ.w i with hcov
  have hmiss : ∀ t, μ.miss t = 1 - cov t := fun t => by
    have := sum_filter_add_sum_filter_not μ.idx (fun i => Covered d (μ.sched i) t) μ.w
    rw [μ.total] at this; unfold Mixed.miss; simp only [hcov]; linarith
  have hcov0 : ∀ t, 0 ≤ cov t := fun t => sum_nonneg fun i hi => μ.nonneg i (mem_filter.1 hi).1
  -- the total protection
  have htot : ∑ t ∈ range T, cov t ≤ B * d := by
    simp only [hcov]
    rw [sum_comm' (t' := μ.idx) (s' := fun i => (range T).filter (fun t => Covered d (μ.sched i) t))
      (fun t i => by simp only [mem_filter, Finset.mem_range]; tauto)]
    calc ∑ i ∈ μ.idx, ∑ t ∈ (range T).filter (fun t => Covered d (μ.sched i) t), μ.w i
        = ∑ i ∈ μ.idx, μ.w i * ((range T).filter (fun t => Covered d (μ.sched i) t)).card := by
          refine sum_congr rfl fun i _ => ?_; rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ μ.idx, μ.w i * (B * d) := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (μ.nonneg i hi)
          have h1 := covered_card T d (μ.sched i)
          have h2 := (μ.feasible i hi).2.1
          have : (((range T).filter (fun t => Covered d (μ.sched i) t)).card : ℝ) ≤ d * (μ.sched i).card := by
            exact_mod_cast h1
          have h3 : (d:ℝ) * (μ.sched i).card ≤ d * B := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)
          linarith
      _ = B * d := by rw [← sum_mul, μ.total, one_mul]
  have hv0 : 0 ≤ v := by
    have := hv 0 hT
    rw [hmiss, Nat.cast_zero, sub_zero] at this
    have hc : cov 0 ≤ 1 := by
      have := sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => Covered d (μ.sched i) 0) μ.idx)
        (fun i hi _ => μ.nonneg i hi)
      rw [μ.total] at this; exact this
    nlinarith
  have hφ1 : φ 1 (B*d/T) ≤ 1 := by
    have := (h.step 0).anti (mem_Ici.2 le_rfl) (mem_Ici.2 (by positivity)) (by positivity : (0:ℝ) ≤ B*d/T)
    rwa [(h.step 0).zero] at this
  rcases le_or_gt (T:ℝ) v with hvT | hvT
  · nlinarith
  -- each step must be protected with probability `(1 - v/n)₊`
  have hstep : ∀ t < T, ramp v ((T:ℝ) - t) ≤ cov t := fun t ht => by
    unfold ramp; split_ifs with h1
    · exact hcov0 t
    · push Not at h1
      have h2 := hv t ht
      rw [hmiss] at h2
      have h3 : (0:ℝ) < T - t := hv0.trans_lt h1
      have h4 : 1 - cov t ≤ v / ((T:ℝ) - t) := by rw [le_div_iff₀ h3]; linarith
      linarith
  have hsum : ∑ i ∈ range T, ramp v ((0:ℝ) + ((i+1 : ℕ):ℝ)) ≤ B * d := by
    refine le_trans (le_of_eq ?_) ((sum_le_sum fun t ht => hstep t (mem_range.1 ht)).trans htot)
    rw [← sum_range_reflect]
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    congr 1
    rw [zero_add, show T - 1 - t + 1 = T - t by omega, Nat.cast_sub (by omega)]
  have hint := (ramp_mono hv0).monotoneOn (Icc (0:ℝ) (0 + T)) |>.integral_le_sum
  rw [zero_add] at hint
  rcases hv0.eq_or_lt with hv00 | hv00
  · -- `v = 0`: everything is protected, so `Bd ≥ T` and `φ₀(Bd/T) = 0`
    subst hv00
    have h1 : ∀ i ∈ range T, ramp 0 ((0:ℝ) + ((i+1 : ℕ):ℝ)) = 1 := fun i _ => by
      unfold ramp; rw [if_neg (by push_cast; linarith), zero_div, sub_zero]
    rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one] at hsum
    have h2 : 1 ≤ (B:ℝ)*d/T := by rw [le_div_iff₀ hT']; linarith
    rw [(h.step 0).vanish _ (by rw [rbar_noDetector]; exact h2), mul_zero]
  · rw [integral_ramp hv00 hvT.le] at hint
    have hψ : 1 - v/T + v/T * Real.log (v/T) ≤ B*d/T := by
      rw [le_div_iff₀ hT']; linarith
    have hx0 : 0 < v/T := div_pos hv00 hT'
    have hx1 : v/T ≤ 1 := (div_le_one hT').2 hvT.le
    have h1 := no_detector_closed_form h hx0 hx1
    have h3 : 0 ≤ 1 - v/T + v/T * Real.log (v/T) := by
      have := Real.one_sub_inv_le_log_of_pos hx0
      have := mul_le_mul_of_nonneg_left this hx0.le
      rw [mul_sub, mul_inv_cancel₀ hx0.ne'] at this; linarith
    have h2 := (h.step 0).anti (mem_Ici.2 h3) (mem_Ici.2 (by positivity)) hψ
    rw [h1] at h2
    have := mul_le_mul_of_nonneg_left h2 hT'.le
    rwa [mul_div_cancel₀ _ hT'.ne'] at this
lemma ramp_le_one {v : ℝ} (hv : 0 ≤ v) (u : ℝ) : ramp v u ≤ 1 := by
  unfold ramp; split_ifs with h
  · exact zero_le_one
  · push Not at h
    have : 0 ≤ v / u := div_nonneg hv (hv.trans h.le); linarith

open Classical in
lemma W_bdd {T B d : ℕ} (hT : 0 < T) :
    BddBelow {v | ∃ μ : Mixed T B d, ∀ t < T, ((T:ℝ) - t) * μ.miss t ≤ v} := by
  refine ⟨0, fun v ⟨μ, hμ⟩ => le_trans ?_ (hμ 0 hT)⟩
  rw [Nat.cast_zero, sub_zero]
  unfold Mixed.miss
  exact mul_nonneg (by positivity) (sum_nonneg fun i hi => μ.nonneg i (mem_filter.1 hi).1)

open Classical in
/-- checking nothing guarantees `T` -/
lemma trivial_mixed {T B d : ℕ} : ∃ μ : Mixed T B d, ∀ t < T, ((T:ℝ) - t) * μ.miss t ≤ T := by
  let μ : Mixed T B d := ⟨Unit, {()}, fun _ => 1, fun _ => ∅, by simp, by simp,
    fun _ _ => ⟨empty_subset _, by simp, by simp⟩⟩
  refine ⟨μ, fun t ht => ?_⟩
  have : μ.miss t ≤ 1 := by
    unfold Mixed.miss
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => zero_le_one)).trans (by simp [μ])
  have h2 : (0:ℝ) ≤ μ.miss t := by unfold Mixed.miss; exact sum_nonneg fun _ _ => zero_le_one
  have h3 : (t:ℝ) ≥ 0 := by positivity
  have h4 : (t:ℝ) < T := by exact_mod_cast ht
  nlinarith

lemma covered_iff {d : ℕ} (hd : 0 < d) (A : Finset ℕ) (t : ℕ) :
    Covered d (A.image (· * d)) t ↔ t / d ∈ A := by
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hs
    have : t / d = j := Nat.div_eq_of_lt_le h1 (by rw [Nat.add_one_mul]; exact h2)
    rwa [this]
  · intro h
    exact ⟨t / d * d, mem_image.2 ⟨_, h, rfl⟩, Nat.div_mul_le_self t d, Nat.lt_div_mul_add hd⟩

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Theorem 4, upper bound**: `W_d(T,B) ≤ T φ₀((Bd/T - d/T)₊)`, by systematic sampling of blocks of `d` steps -/
theorem upper (h : IsLaw noDetector 0 φ) {T B d : ℕ} (hT : 0 < T) (hd : 0 < d) (hρ : (B:ℝ)*d/T ≤ 1) :
    W T B d ≤ T * φ 1 (max 0 (B*d/T - d/T)) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rcases Nat.lt_or_ge B 2 with hB | hB
  · -- at most one check: the bound is `T`
    have h0 : max 0 ((B:ℝ)*d/T - d/T) = 0 := by
      refine max_eq_left ?_
      have : (B:ℝ) ≤ 1 := by exact_mod_cast (by omega : B ≤ 1)
      rw [sub_nonpos]; exact div_le_div_of_nonneg_right (by nlinarith) hT'.le
    rw [h0, (h.step 0).zero, mul_one]
    exact csInf_le (W_bdd hT) trivial_mixed
  -- the loss level `w` that the law affords with one check fewer
  set x := ((B:ℝ) - 1) * d / T with hx
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hx0 : 0 ≤ x := by rw [hx]; exact div_nonneg (mul_nonneg (by linarith) hd'.le) hT'.le
  have hx1 : x < 1 := by
    rw [hx, div_lt_one hT']
    have := (div_le_one hT').1 hρ; nlinarith
  have hmax : max 0 ((B:ℝ)*d/T - d/T) = x := by
    have : (B:ℝ)*d/T - d/T = x := by rw [hx]; ring
    rw [this, max_eq_right hx0]
  rw [hmax]
  set w := T * φ 1 x with hw
  have hr : x ∈ Ico 0 (noDetector.rbar 0) := ⟨hx0, by rw [rbar_noDetector]; exact hx1⟩
  have hφ0 : 0 < φ 1 x := (h.step 0).pos x hr
  have hφ1 : φ 1 x ≤ 1 := by
    have := (h.step 0).anti (mem_Ici.2 le_rfl) (mem_Ici.2 hx0) hx0; rwa [(h.step 0).zero] at this
  have hw0 : 0 < w := mul_pos hT' hφ0
  have hwT : w ≤ T := by rw [hw]; nlinarith
  -- block `j` (steps `jd, …, jd+d-1`) is checked at its start with probability `c j`
  set c : ℕ → ℝ := fun j => if j * d < T then ramp w ((T:ℝ) - (j * d : ℕ)) else 0 with hc
  have hc01 : ∀ j, 0 ≤ c j ∧ c j ≤ 1 := fun j => by
    simp only [hc]; split_ifs
    · exact ⟨ramp_nonneg hw0.le _, ramp_le_one hw0.le _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  -- the budget suffices: `∑ c ≤ B`
  have hbud : ∑ j ∈ range T, c j ≤ B := by
    set f := ramp w with hf
    have hfi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b := fun a b =>
      (ramp_mono hw0.le).intervalIntegrable
    set a : ℕ → ℝ := fun k => (T:ℝ) - ((T-1-k : ℕ):ℝ) * d with ha
    have hstep : ∀ k < T-1, a (k+1) = a k + d := fun k hk => by
      simp only [ha]
      have e1 : T-1-k = (T-1-(k+1)) + 1 := by omega
      have : ((T-1-k : ℕ):ℝ) = ((T-1-(k+1) : ℕ):ℝ) + 1 := by rw [e1]; push_cast; ring
      rw [this]; ring
    have hblock : ∀ k < T-1, d * c (T-1-k) ≤ ∫ u in a k..a (k+1), f u := fun k hk => by
      rw [hstep k hk]
      simp only [hc]
      split_ifs with h1
      · have e1 : (T:ℝ) - ((T-1-k) * d : ℕ) = a k := by simp only [ha]; push_cast; ring
        rw [e1]
        have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith : a k ≤ a k + d)
          (intervalIntegrable_const (c := f (a k))) (hfi _ _) (fun u hu => ramp_mono hw0.le hu.1)
        rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at this
        exact this
      · rw [mul_zero]
        exact intervalIntegral.integral_nonneg (by linarith) fun u _ => ramp_nonneg hw0.le u
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := MeasureTheory.volume)
      (a := a) (n := T-1) (fun k _ => hfi _ _)
    have ha0 : a (T-1) = T := by simp [ha]
    -- the part below `0` carries nothing
    have hlow : 0 ≤ ∫ u in (0:ℝ)..a 0, f u := by
      rcases le_or_gt 0 (a 0) with h1 | h1
      · exact intervalIntegral.integral_nonneg h1 fun u _ => ramp_nonneg hw0.le u
      · rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun u hu => by
          rw [uIcc_of_ge h1.le] at hu
          simp only [hf, ramp]; rw [if_pos (by linarith [hu.2])])]
        simp
    have hall := intervalIntegral.integral_add_adjacent_intervals (hfi 0 (a 0)) (hfi (a 0) (a (T-1)))
    rw [ha0, hf, integral_ramp hw0 hwT, mul_div_cancel_left₀ _ hT'.ne', psi_phi h hx0 hx1] at hall
    have hsum1 : (d:ℝ) * ∑ k ∈ range (T-1), c (T-1-k) ≤ T * x := by
      rw [mul_sum]
      calc ∑ k ∈ range (T-1), (d:ℝ) * c (T-1-k) ≤ ∑ k ∈ range (T-1), ∫ u in a k..a (k+1), f u :=
            sum_le_sum fun k hk => hblock k (mem_range.1 hk)
        _ = ∫ u in a 0..a (T-1), f u := hadj
        _ ≤ T * x := by rw [ha0]; linarith
    have hre : ∑ k ∈ range (T-1), c (T-1-k) = ∑ j ∈ range (T-1), c (j+1) := by
      rw [← sum_range_reflect (fun j => c (j+1)) (T-1)]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.1 hk; congr 1; omega
    have hTx : (T:ℝ) * x = (B - 1) * d := by rw [hx]; field_simp
    rw [hre, hTx] at hsum1
    have hs1 : ∑ j ∈ range (T-1), c (j+1) ≤ B - 1 := by
      have h5 : (d:ℝ) * ∑ j ∈ range (T-1), c (j+1) ≤ d * (B - 1) := by linarith [hsum1]
      exact le_of_mul_le_mul_left h5 hd'
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T-1, by omega⟩
    rw [sum_range_succ']
    simp only [Nat.add_sub_cancel] at hs1
    linarith [(hc01 0).2]
  -- the rounding
  obtain ⟨F, hF0, hF1, supp, w', w0, wt, wsub, wmarg, wcard, wmass⟩ := Rounding.exists_mixture c hc01 T
  have hzero : ∀ A ∈ supp, w' A ≠ 0 → ∀ j ∈ A, c j ≠ 0 := fun A hA hne j hj hcj => by
    have hjT : j < T := mem_range.1 (wsub A hA hj)
    have h1 := wmarg j hjT
    rw [hcj] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg (fun B hB => w0 B (mem_filter.1 hB).1)).1 h1 A (mem_filter.2 ⟨hA, hj⟩)
    exact hne h2
  have hcardB : ∀ A ∈ supp, w' A ≠ 0 → A.card ≤ B := fun A hA hne => by
    rcases wcard A hA hne with h1 | h1
    · rw [h1]; exact_mod_cast hF0.trans hbud
    · have hpos : 0 < w' A := lt_of_le_of_ne (w0 A hA) (Ne.symm hne)
      have h2 : w' A ≤ ∑ S ∈ supp with S.card = F+1, w' S :=
        single_le_sum (fun S hS => w0 S (mem_filter.1 hS).1) (mem_filter.2 ⟨hA, h1⟩)
      rw [wmass] at h2
      have : (F:ℝ) < B := by linarith
      rw [h1]; exact_mod_cast (by exact_mod_cast this : F < B)
  let μ : Mixed T B d := {
    ι := Finset ℕ
    idx := supp.filter (fun A => w' A ≠ 0)
    w := w'
    sched := fun A => A.image (· * d)
    nonneg := fun A hA => w0 A (mem_filter.1 hA).1
    total := by rw [sum_filter_ne_zero, wt]
    feasible := fun A hA => by
      obtain ⟨hA, hne⟩ := mem_filter.1 hA
      refine ⟨fun s hs => ?_, (card_image_le).trans (hcardB A hA hne), fun s hs s' hs' hss => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hs
        have := hzero A hA hne j hj
        simp only [hc] at this
        split_ifs at this with h1
        · exact mem_range.2 h1
        · exact absurd rfl this
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hs
        obtain ⟨j', -, rfl⟩ := mem_image.1 hs'
        have : j < j' := lt_of_mul_lt_mul_right hss (Nat.zero_le d)
        calc j * d + d = (j+1) * d := by ring
          _ ≤ j' * d := Nat.mul_le_mul_right d this }
  refine csInf_le (W_bdd hT) ⟨μ, fun t ht => ?_⟩
  set j := t / d with hj
  have hjd : j * d ≤ t := Nat.div_mul_le_self t d
  have hjT : j < T := lt_of_le_of_lt (Nat.div_le_self t d) ht
  have hmiss : μ.miss t = 1 - c j := by
    unfold Mixed.miss
    simp only [μ, covered_iff hd]
    rw [filter_filter, ← wmarg j hjT]
    have := sum_filter_add_sum_filter_not supp (fun A => j ∈ A) w'
    rw [wt] at this
    rw [← this, add_sub_cancel_left, ← sum_filter_ne_zero (s := supp.filter (fun A => ¬ j ∈ A)), filter_filter]
    congr 1; ext A; simp [and_comm, hj]
  rw [hmiss]
  have hcj : c j = ramp w ((T:ℝ) - (j * d : ℕ)) := by simp only [hc]; rw [if_pos (by omega)]
  rw [hcj]
  have hn : (T:ℝ) - t ≤ (T:ℝ) - (j * d : ℕ) := by
    have : ((j * d : ℕ):ℝ) ≤ t := by exact_mod_cast hjd
    linarith
  have hn0 : (0:ℝ) < T - t := by have : (t:ℝ) < T := by exact_mod_cast ht
                                 linarith
  unfold ramp
  split_ifs with h1
  · rw [sub_zero, mul_one]; linarith
  · push Not at h1
    have hN : (0:ℝ) < (T:ℝ) - (j * d : ℕ) := hw0.trans h1
    rw [sub_sub_cancel]
    calc ((T:ℝ) - t) * (w / ((T:ℝ) - (j * d : ℕ))) ≤ ((T:ℝ) - (j * d : ℕ)) * (w / ((T:ℝ) - (j * d : ℕ))) :=
          mul_le_mul_of_nonneg_right hn (div_nonneg hw0.le hN.le)
      _ = w := by field_simp

/-- **Theorem 4**: with `ρ = Bd/T ≤ 1`, `φ₀(ρ) ≤ W_d(T,B)/T ≤ φ₀((ρ - d/T)₊)` -/
theorem oblivious_bounds (h : IsLaw noDetector 0 φ) {T B d : ℕ} (hT : 0 < T) (hd : 0 < d)
    (hρ : (B:ℝ)*d/T ≤ 1) :
    φ 1 (B*d/T) ≤ W T B d / T ∧ W T B d / T ≤ φ 1 (max 0 (B*d/T - d/T)) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  constructor
  · rw [le_div_iff₀ hT', mul_comm]
    refine le_csInf ?_ fun v ⟨μ, hμ⟩ => lower h hT μ hμ
    obtain ⟨μ, hμ⟩ := trivial_mixed (T := T) (B := B) (d := d)
    exact ⟨_, μ, hμ⟩
  · rw [div_le_iff₀ hT', mul_comm]; exact upper h hT hd hρ
/-- **Theorem 4**, comparison: for `d = e + 1 ≥ 2` and `ρ ∈ (0,1)`, the adaptive limit `χ_d(ρ) = φ₀^{(d)}(ρ/d)`
(the law with radius `d`, the limit of `V₀(T,B)/T` when `Bd/T → ρ` by `value_tendsto`) exceeds the
oblivious limit `φ₀(ρ)`. -/
theorem adaptive_gt_oblivious {ψ : ℕ → ℝ → ℝ} (h1 : IsLaw noDetector 0 φ) {e : ℕ} (he : 0 < e)
    (hd : IsLaw noDetector e ψ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    φ 1 ρ < ψ 1 (ρ / (e+1)) := by
  have hr : ρ ∈ Ico 0 (noDetector.rbar 0) := ⟨hρ0.le, by rw [rbar_noDetector]; exact hρ1⟩
  set x := φ 1 ρ with hx
  have hx0 : 0 < x := (h1.step 0).pos ρ hr
  have hx1 : x < 1 := by
    have := (h1.step 0).strictAnti ⟨le_rfl, by rw [rbar_noDetector]; exact one_pos⟩ hr hρ0
    rwa [(h1.step 0).zero] at this
  have hψ := psi_phi h1 hρ0.le hρ1
  rw [← hx] at hψ
  set d : ℝ := (e:ℝ) + 1 with hdd
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have hd0 : 0 < d := by positivity
  set r := (1 - x - x / (e+1) * Real.log (((e+1) - e*x) / x)) / (e+1) with hr'
  have hcl := radius_closed_form hd hx0 hx1.le
  rw [← hr'] at hcl
  -- `d r > ψ(x) = ρ`
  have hpos : 0 < d - e*x := by rw [hdd]; nlinarith
  have hkey : d - e*x < (1/x)^e := by
    have hx' : 0 < 1/x := by positivity
    have hb := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ 1/x - 1) e
    rw [add_sub_cancel] at hb
    have h2 : 1 - x < 1/x - 1 := by
      have h1x : 0 < 1 - x := by linarith
      have h6 : 0 < (1 - x)^2 / x := by positivity
      have e1 : 1/x - 1 - (1 - x) = (1-x)^2/x := by field_simp
      linarith
    have h3 : (e:ℝ) * (1 - x) < e * (1/x - 1) := mul_lt_mul_of_pos_left h2 (by linarith)
    rw [hdd]; linarith
  have hlog : Real.log (d - e*x) < -(e * Real.log x) := by
    have := Real.log_lt_log hpos hkey
    rwa [Real.log_pow, one_div, Real.log_inv, mul_neg] at this
  have hdr : ρ < d * r := by
    rw [hr', ← hψ, ← hdd, mul_div_cancel₀ _ hd0.ne', Real.log_div hpos.ne' hx0.ne']
    have h4 : x / d * (Real.log (d - e*x) - Real.log x) < x / d * (-(e * Real.log x) - Real.log x) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h5 : x / d * (-(e * Real.log x) - Real.log x) = - (x * Real.log x) := by rw [hdd]; field_simp; ring
    linarith
  -- so the radius-`d` law at `ρ/d` is above `x`
  have hrb : r < noDetector.rbar e := by
    by_contra hc; push Not at hc
    rw [(hd.step 0).vanish r hc] at hcl; linarith
  have hlt : ρ / d < r := by rw [div_lt_iff₀ hd0]; linarith
  have := (hd.step 0).strictAnti ⟨by positivity, hlt.trans hrb⟩ ⟨(by positivity : (0:ℝ) ≤ ρ/d).trans hlt.le, hrb⟩ hlt
  rw [hcl] at this
  exact this
end
end Oblivious
end PacingLaw
