import PacingLaw.SilentMain
import PacingLaw.Reserve
/-! # Theorem 2, upper bound: `V_m(T,B) ≤ T φ_m(B/T) + C_m T^{3/4}`, `C_m = (m+1)(m+2)√(2d/κ)`
The defender follows the law with no reserve.  Instead of Doob's inequality, the budget deviation is
controlled by the quadratic potential of the proof of Theorem 5 (`√D ≤ ¾ s + D²/(4 s³)`), which gives the
same rate with a smaller constant, `2 (m+1) √(d/κ) ≤ C_m`. -/
open Set Filter Topology

namespace PacingLaw
open Roc

section
variable {R : Roc} {e : ℕ} {φ : ℕ → ℝ → ℝ}

lemma kappa_le_one (R : Roc) : R.κ ≤ 1 := by
  have := R.lik 1 (right_mem_Icc.2 zero_le_one); rwa [R.one, mul_one] at this

/-- `κ ≤ d r̄` -/
lemma kappa_le_rbar (R : Roc) (e : ℕ) : R.κ ≤ (1 + e) * R.rbar e := by
  have hg := R.g_ge (le_refl (1:ℝ))
  have hg0 := R.g_nonneg (le_refl (1:ℝ))
  have hg1 := (R.g_mem (le_refl (1:ℝ))).1.2
  have hd := den_pos (R := R) (e := e) (le_refl (1:ℝ))
  have he : (0:ℝ) ≤ e := by positivity
  have hk1 := kappa_le_one R
  unfold rbar G
  rw [mul_div_assoc', le_div_iff₀ hd]
  have := mul_nonneg (mul_nonneg he hg0) (sub_nonneg.2 hk1)
  nlinarith

namespace IsLaw

/-- `φ_0(r) ≥ 1 - √(2dr/κ)`, through the silent law with `k = 1`, which is `φ_0` -/
lemma phi_one_sq (h : IsLaw R e φ) {r : ℝ} (hr : r ∈ Ioo 0 (R.rbar e)) :
    R.κ * (1 - φ 1 r)^2 ≤ 2 * (1 + e) * r := by
  obtain ⟨ζ, hζ⟩ := exists_silent (k := 1) R e one_pos
  have hr' : r ∈ Ico 0 (R.rbar e) := ⟨hr.1.le, hr.2⟩
  have e1 : ζ r = φ (0+1) r := (silence_costs h (m := 0) hζ hr).1 rfl
  have hp := hζ.pos r hr'
  have hq := sbeta_quad (R := R) (e := e) (k := 1) one_pos (n := 1) hp.1 hp.2
  rw [hζ.beta_eq hr'] at hq
  have e2 : φ 1 r = ζ r := e1.symm
  rw [e2]
  have : (2:ℝ) * ((1 + e) * ((1:ℕ):ℝ)) * 1 * r = 2 * (1 + e) * r := by push_cast; ring
  linarith

lemma P0_le (h : IsLaw R e φ) {r : ℝ} (hr : r ∈ Ioo 0 (R.rbar e)) : ∀ k, P φ 0 r ≤ P φ k r
  | 0 => le_rfl
  | k+1 => (P0_le h hr k).trans (h.escalation k hr).le

/-- `φ_m ≥ φ_0^{m+1}`, by escalation -/
lemma pow_le (h : IsLaw R e φ) {r : ℝ} (hr : r ∈ Ioo 0 (R.rbar e)) : ∀ k, φ 1 r ^ (k+1) ≤ φ (k+1) r
  | 0 => by simp
  | k+1 => by
      have hr' : r ∈ Ico 0 (R.rbar e) := ⟨hr.1.le, hr.2⟩
      have e0 : P φ 0 r = φ 1 r := by simp [P, h.base]
      have e1 : φ (k+1+1) r = P φ (k+1) r * φ (k+1) r := by
        unfold P; rw [div_mul_cancel₀ _ (h.pos (k+1) r hr').ne']
      rw [e1, pow_succ']
      have h1 := P0_le h hr (k+1)
      rw [e0] at h1
      exact mul_le_mul h1 (pow_le h hr k) (pow_nonneg (h.nonneg 1 r hr.1.le) _) (h.P_pos (k+1) hr').le

/-- **Lemma `lem:mod`**, first part: `1 - φ_m(r) ≤ (m+1) √(2dr/κ)` -/
theorem modulus (h : IsLaw R e φ) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    1 - φ (k+1) r ≤ (k+1) * √(2 * (1 + e) * r / R.κ) := by
  have hκ := R.κ_pos
  have hk : (0:ℝ) ≤ k := by positivity
  rcases hr.eq_or_lt with h0 | h0
  · rw [← h0, (h.step k).zero, sub_self]; positivity
  rcases lt_or_ge r (R.rbar e) with h1 | h1
  · have hr' : r ∈ Ioo 0 (R.rbar e) := ⟨h0, h1⟩
    set x := φ 1 r with hx
    have hx0 : 0 ≤ x := h.nonneg 1 r hr
    have hx1 : x ≤ 1 := by
      have := (h.step 0).le r hr; rw [h.base] at this; exact this
    have hsq : 1 - x ≤ √(2 * (1 + e) * r / R.κ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hκ]; have := h.phi_one_sq hr'; linarith
    have hb := one_add_mul_le_pow (a := x - 1) (by linarith) (k+1)
    rw [add_sub_cancel] at hb
    have hp := h.pow_le hr' k
    push_cast at hb
    nlinarith
  · rw [(h.step k).vanish r h1, sub_zero]
    have h2 : 1 ≤ √(2 * (1 + e) * r / R.κ) := by
      rw [Real.one_le_sqrt, le_div_iff₀ hκ]
      have := kappa_le_rbar R e
      have : (0:ℝ) ≤ e := by positivity
      nlinarith [rbar_pos (R := R) (e := e)]
    nlinarith

/-- scaled form: `n - U_m(n,c) ≤ (m+1) √(2d n c/κ)` -/
lemma modulus_scaled (h : IsLaw R e φ) (k : ℕ) {n c : ℝ} (hn : 0 < n) (hc : 0 ≤ c) :
    n ≤ n * φ (k+1) (c/n) + (k+1) * √(2 * (1 + e) * n * c / R.κ) := by
  have h1 := mul_le_mul_of_nonneg_left (h.modulus k (div_nonneg hc hn.le)) hn.le
  have h2 : n * √(2 * (1 + e) * (c/n) / R.κ) = √(2 * (1 + e) * n * c / R.κ) := by
    rw [← Real.sqrt_sq hn.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le]
    congr 1; field_simp
  nlinarith

/-- the quadratic potential -/
noncomputable def quadPot (s : ℝ) (n : ℕ) (δ : ℝ) : ℝ := 3/4 * s + ((max 0 δ)^2 + n/4) / (4 * s^3)

lemma quadPot_nonneg {s : ℝ} (hs : 0 < s) (n : ℕ) (δ : ℝ) : 0 ≤ quadPot s n δ := by
  unfold quadPot; positivity

lemma quadPot_mono {s : ℝ} (hs : 0 < s) {n n' : ℕ} {δ δ' : ℝ} (hn : n ≤ n') (hδ : δ ≤ δ') :
    quadPot s n δ ≤ quadPot s n' δ' := by
  unfold quadPot
  have h1 : (max 0 δ)^2 ≤ (max 0 δ')^2 :=
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl hδ) 2
  have h2 : (n:ℝ) ≤ n' := by exact_mod_cast hn
  gcongr

set_option maxHeartbeats 1000000 in
/-- the potential argument: following the law from any planned budget `c` -/
lemma quad_potential (h : IsLaw R e φ) {s : ℝ} (hs : 0 < s) (T : ℕ) : ∀ k n b : ℕ, n ≤ T → ∀ c : ℝ, 0 ≤ c →
    val R e (fun n => (n:ℝ)) (k+1) n b ≤ n * φ (k+1) (c/n) +
      (k+1) * √(2 * (1 + e) * T / R.κ) * quadPot s n (c - b + ((e+1) * burnRate R e φ k n c + k))
  | k, 0, b, _, c, hc => by
      rw [val_done, Nat.cast_zero, zero_mul, zero_add]
      have := quadPot_nonneg hs 0 (c - b + ((e+1) * burnRate R e φ k (0:ℕ) c + k))
      exact mul_nonneg (by positivity) this
  | k, n+1, 0, hn, c, hc => by
      rw [val_no_budget]
      set A := √(2 * (1 + e) * T / R.κ) with hA
      have hκ := R.κ_pos
      have hN : (0:ℝ) < ((n+1 : ℕ):ℝ) := by positivity
      have h1 := (h.burnRate_mem k (n := ((n+1 : ℕ):ℝ)) (c := c) hN.le hc).1
      set δ := c - ((0:ℕ):ℝ) + ((e+1) * burnRate R e φ k (n+1 : ℕ) c + k) with hδ
      have hcδ : c ≤ δ := by
        rw [hδ, Nat.cast_zero, sub_zero]
        have : (0:ℝ) ≤ (e+1) * burnRate R e φ k (n+1 : ℕ) c := mul_nonneg (by positivity) h1
        have : (0:ℝ) ≤ k := by positivity
        linarith
      have hmod := h.modulus_scaled k hN hc
      have hT : ((n+1 : ℕ):ℝ) ≤ T := by exact_mod_cast hn
      have h2 : √(2 * (1 + e) * ((n+1 : ℕ):ℝ) * c / R.κ) ≤ A * √(max 0 δ) := by
        rw [hA, ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have h3 : c ≤ max 0 δ := hcδ.trans (le_max_right _ _)
        have h4 : 2 * (1 + e) * ((n+1 : ℕ):ℝ) * c / R.κ = (2 * (1 + e) * ((n+1 : ℕ):ℝ) / R.κ) * c := by ring
        have h5 : 2 * (1 + e) * (T:ℝ) / R.κ * max 0 δ = (2 * (1 + e) * T / R.κ) * max 0 δ := rfl
        rw [h4]
        exact mul_le_mul (div_le_div_of_nonneg_right (by gcongr) hκ.le) h3 hc (by positivity)
      have h6 : √(max 0 δ) ≤ quadPot s (n+1) δ := by
        have := Silent.sqrt_le_sq (le_max_left 0 δ) hs
        unfold quadPot
        have : (0:ℝ) ≤ ((n+1 : ℕ):ℝ)/4/(4*s^3) := by positivity
        rw [add_div]; linarith
      have hA0 : 0 ≤ A := Real.sqrt_nonneg _
      have h7 : ((n+1-k : ℕ):ℝ) ≤ ((n+1 : ℕ):ℝ) := by exact_mod_cast Nat.sub_le _ _
      have h8 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h6 hA0))
        (by positivity : (0:ℝ) ≤ (k:ℝ)+1)
      have : ((k:ℝ)+1) * (A * quadPot s (n+1) δ) = ((k:ℝ)+1) * A * quadPot s (n+1) δ := by ring
      linarith
  | k, n+1, b+1, hn, c, hc => by
      have hℓ : ∀ n : ℕ, (0:ℝ) ≤ n := fun n => by positivity
      have hT : (0:ℝ) ≤ T := by positivity
      have he0 : (0:ℝ) ≤ e := by positivity
      have hN : (0:ℝ) < ((n+1 : ℕ):ℝ) := by positivity
      have hrbd := rbar_le (R := R) (e := e)
      set A := √(2 * (1 + e) * T / R.κ) with hA
      have hA0 : 0 ≤ A := Real.sqrt_nonneg _
      obtain ⟨c₀, c₁, hc0, hc1, v0, v1, p0, p1, r1, r0, m1, m2⟩ := h.transition k n hc
      set a := burnRate R e φ k ((n+1 : ℕ):ℝ) c with ha
      set a₀ := burnRate R e φ k (n:ℝ) c₀ with ha0
      set a₁ := burnRate R e φ k ((n-e : ℕ):ℝ) c₁ with ha1
      have ba := h.burnRate_mem k hN.le hc
      have ba0 := h.burnRate_mem k (hℓ n) hc0
      have ba1 := h.burnRate_mem k (hℓ (n-e)) hc1
      rw [← ha] at ba; rw [← ha0] at ba0; rw [← ha1] at ba1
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
          have := quadPot_nonneg hs (n+1) (c - (b+1 : ℕ) + ((e+1) * a + ((0:ℕ):ℝ)))
          refine le_trans (by simpa using hcov) (le_add_of_nonneg_right (by positivity))
        | j+1 =>
          have ih := quad_potential h hs T j n (b+1) (by omega) c hc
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
          have h2 : quadPot s n (c - (b+1 : ℕ) + ((e+1) * burnRate R e φ j n c + j)) ≤
              quadPot s (n+1) (c - (b+1 : ℕ) + ((e+1) * a + (j+1 : ℕ))) := by
            refine quadPot_mono hs (Nat.le_succ n) ?_
            have h3 : ((e:ℝ)+1) * burnRate R e φ j n c ≤ 1 := by nlinarith [bj.2]
            have h4 : 0 ≤ ((e:ℝ)+1) * a := mul_nonneg (by positivity) ba.1
            push_cast; linarith
          have hQ0 := quadPot_nonneg hs n (c - (b+1 : ℕ) + ((e+1) * burnRate R e φ j n c + j))
          have hjk : ((j:ℝ)+1) ≤ ((j+1 : ℕ):ℝ) + 1 := by push_cast; linarith
          have hE : ((j:ℝ)+1) * A * quadPot s n (c - (b+1 : ℕ) + ((e+1) * burnRate R e φ j n c + j)) ≤
              (((j+1 : ℕ):ℝ)+1) * A * quadPot s (n+1) (c - (b+1 : ℕ) + ((e+1) * a + (j+1 : ℕ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hjk hA0) h2 hQ0 (by positivity)
          have hE0 : 0 ≤ ((j:ℝ)+1) * A * quadPot s n (c - (b+1 : ℕ) + ((e+1) * burnRate R e φ j n c + j)) := by
            positivity
          calc (1 - R.f q) * val R e (fun n => (n:ℝ)) (j+1) n (b+1)
              ≤ (1 - R.f q) * (n * φ (j+1) (c/n) +
                ((j:ℝ)+1) * A * quadPot s n (c - (b+1 : ℕ) + ((e+1) * burnRate R e φ j n c + j))) :=
                mul_le_mul_of_nonneg_left ih hf0
            _ ≤ _ := by
                rw [mul_add]
                refine add_le_add ((mul_le_mul_of_nonneg_left h1 hf0).trans hcov) ?_
                nlinarith
      · -- a wait
        have iw := quad_potential h hs T k n (b+1) (by omega) c₀ hc0
        have ic := quad_potential h hs T k (n-e) b (by omega) c₁ hc1
        rw [← ha0] at iw; rw [← ha1] at ic
        set z := c - (b+1 : ℕ) + ((e+1) * a + k) with hz
        set x := c₀ - (b+1 : ℕ) + ((e+1) * a₀ + k) with hx
        set y := c₁ - b + ((e+1) * a₁ + k) with hy
        have hxz : x ≤ z - a := by rw [hx, hz]; nlinarith
        have hyz : y ≤ z + 1 - (1+e)*a := by rw [hy, hz]; push_cast; nlinarith
        have hae : (e:ℝ) * a ≤ 1 := by nlinarith [ba.2]
        have hsm := Silent.second_moment hq he0 ba.1 hae hqa hxz hyz
        have hnn : ((n-e : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n e
        have hpot : (1-q) * quadPot s n x + q * quadPot s (n-e) y ≤ quadPot s (n+1) z := by
          unfold quadPot
          have hs3 : 0 < 4 * s^3 := by positivity
          have key : (1-q) * ((max 0 x)^2 + (n:ℝ)/4) + q * ((max 0 y)^2 + ((n-e : ℕ):ℝ)/4) ≤
              (max 0 z)^2 + ((n+1 : ℕ):ℝ)/4 := by
            push_cast; nlinarith [hq.1, hq.2]
          calc (1-q) * (3/4 * s + ((max 0 x)^2 + (n:ℝ)/4) / (4 * s^3)) +
                q * (3/4 * s + ((max 0 y)^2 + ((n-e : ℕ):ℝ)/4) / (4 * s^3))
              = 3/4 * s + ((1-q) * ((max 0 x)^2 + (n:ℝ)/4) + q * ((max 0 y)^2 + ((n-e : ℕ):ℝ)/4)) / (4 * s^3) := by
                ring
            _ ≤ 3/4 * s + ((max 0 z)^2 + ((n+1 : ℕ):ℝ)/4) / (4 * s^3) := by gcongr
        set W := ((n+1 : ℕ):ℝ) * φ (k+1) (c / (n+1 : ℕ)) with hW
        set K := ((k:ℝ)+1) * A with hK
        have hK0 : 0 ≤ K := by positivity
        have j0 := mul_le_mul_of_nonneg_left (iw.trans (add_le_add v0 le_rfl)) (sub_nonneg.2 hq.2)
        have j1 := mul_le_mul_of_nonneg_left (ic.trans (add_le_add v1 le_rfl)) hq.1
        calc (1-q) * val R e (fun n => (n:ℝ)) (k+1) n (b+1) + q * val R e (fun n => (n:ℝ)) (k+1) (n-e) b
            ≤ (1-q) * (W + K * quadPot s n x) + q * (W + K * quadPot s (n-e) y) := add_le_add j0 j1
          _ = W + K * ((1-q) * quadPot s n x + q * quadPot s (n-e) y) := by ring
          _ ≤ W + K * quadPot s (n+1) z := by gcongr
termination_by k n _ => (k, n)
decreasing_by all_goals simp_wf; omega

/-- **Theorem 2, upper bound**: `V_m(T,B) ≤ T φ_m(B/T) + C_m T^{3/4}` with `C_m = (m+1)(m+2)√(2d/κ)`,
`d = e + 1`, for every buffer, detector, protection radius and budget (the paper states it for `B ≤ T`). -/
theorem finite_upper (h : IsLaw R e φ) (m T B : ℕ) :
    V R e m T B ≤ T * φ (m+1) (B/T) + (m+1) * (m+2) * √(2 * (e+1) / R.κ) * (T:ℝ)^(3/4:ℝ) := by
  have hκ := R.κ_pos
  have hk1 := kappa_le_one R
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT
    simp only [V, val_done, Nat.cast_zero, zero_mul, zero_add]
    rw [Real.zero_rpow (by norm_num), mul_zero]
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  set s := (T:ℝ)^(1/4:ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hT0 _
  have hs4 : s^4 = T := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
  have hs3 : s^3 = (T:ℝ)^(3/4:ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
  have hs2 : √(T:ℝ) = s^2 := by
    rw [Real.sqrt_eq_rpow, hs, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
  set C0 := √(2 * (e+1) / R.κ) with hC0
  have hC1 : 1 ≤ C0 := by
    rw [hC0, Real.one_le_sqrt, le_div_iff₀ hκ]
    have : (0:ℝ) ≤ e := by positivity
    linarith
  have hm0 : (0:ℝ) ≤ m := by positivity
  have hφ0 : 0 ≤ (T:ℝ) * φ (m+1) (B/T) := mul_nonneg hT0.le (h.nonneg _ _ (by positivity))
  rw [← hs3]
  rcases lt_or_ge (T:ℝ) (((m:ℝ)+1)^2) with hTm | hTm
  · -- short horizons: the loss is at most `T`
    have h1 := val_le_horizon R e m T B
    have h2 : s ≤ (m:ℝ)+1 := by
      have h5 : ((m:ℝ)+1)^2 ≤ ((m:ℝ)+1)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have : s^4 ≤ ((m:ℝ)+1)^4 := by rw [hs4]; linarith
      exact (pow_le_pow_iff_left₀ hs0.le (by positivity) (by norm_num)).1 this
    have h3 : (T:ℝ) = s * s^3 := by rw [← hs4]; ring
    have h4 : s * s^3 ≤ ((m:ℝ)+1) * (m+2) * C0 * s^3 := by
      have : s ≤ ((m:ℝ)+1) * (m+2) * C0 := by
        calc s ≤ (m:ℝ)+1 := h2
          _ = ((m:ℝ)+1) * 1 * 1 := by ring
          _ ≤ ((m:ℝ)+1) * (m+2) * C0 := by gcongr; linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have : V R e m T B ≤ T := h1
    linarith
  · have hp := h.quad_potential hs0 T m T B le_rfl B (by positivity)
    set a := burnRate R e φ m (T:ℕ) (B:ℝ) with ha
    have ba := h.burnRate_mem m hT0.le (Nat.cast_nonneg (α := ℝ) B)
    rw [← ha] at ba
    have hrbd := rbar_le (R := R) (e := e)
    have hea : ((e:ℝ)+1) * a ≤ 1 := by nlinarith [ba.2]
    have hδ0 : 0 ≤ (B:ℝ) - B + ((e+1) * a + m) := by
      have := mul_nonneg (by positivity : (0:ℝ) ≤ (e:ℝ)+1) ba.1; linarith
    have hδ1 : (B:ℝ) - B + ((e+1) * a + m) ≤ (m:ℝ)+1 := by linarith
    have hQ : quadPot s T ((B:ℝ) - B + ((e+1) * a + m)) ≤ ((m:ℝ)+2) * s := by
      unfold quadPot
      rw [max_eq_right hδ0]
      have h1 : ((B:ℝ) - B + ((e+1) * a + m))^2 ≤ T := by
        have := pow_le_pow_left₀ hδ0 hδ1 2; linarith
      have h2 : ((B:ℝ) - B + ((e+1) * a + m))^2 + (T:ℝ)/4 ≤ 5/4 * s^4 := by rw [hs4]; linarith
      have h3 : (((B:ℝ) - B + ((e+1) * a + m))^2 + (T:ℝ)/4) / (4 * s^3) ≤ 5/16 * s := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have : 2 * s ≤ ((m:ℝ)+2) * s := by nlinarith
      linarith
    have hA : √(2 * (1 + e) * (T:ℝ) / R.κ) = C0 * s^2 := by
      rw [← hs2, hC0, ← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [hA] at hp
    have hQ0 := quadPot_nonneg hs0 T ((B:ℝ) - B + ((e+1) * a + m))
    have h5 : ((m:ℝ)+1) * (C0 * s^2) * quadPot s T ((B:ℝ) - B + ((e+1) * a + m)) ≤
        ((m:ℝ)+1) * (C0 * s^2) * (((m:ℝ)+2) * s) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    have h6 : ((m:ℝ)+1) * (C0 * s^2) * (((m:ℝ)+2) * s) = ((m:ℝ)+1) * (m+2) * C0 * s^3 := by ring
    have : V R e m T B = val R e (fun n => (n:ℝ)) (m+1) T B := rfl
    linarith

end IsLaw
end
end PacingLaw
