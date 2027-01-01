import PacingLaw.Rate
import PacingLaw.Ode
import PacingLaw.Game
/-! # The pacing law: escalation, convexity, and the lower bound at every horizon
(Theorem 1 (ii)–(iv) and the lower bound of Theorem 2) -/
open Set Filter Topology

namespace PacingLaw
open Roc

/-- `ψ` is the law one buffer level above `φ` (Theorem 1 (i), (ii)) -/
structure Step (R : Roc) (e : ℕ) (φ ψ : ℝ → ℝ) : Prop where
  zero : ψ 0 = 1
  cont : ContinuousOn ψ (Ici 0)
  anti : AntitoneOn ψ (Ici 0)
  pos : ∀ r ∈ Ico 0 (R.rbar e), 0 < ψ r
  vanish : ∀ r, R.rbar e ≤ r → ψ r = 0
  le : ∀ r, 0 ≤ r → ψ r ≤ φ r
  burn : ∀ r ∈ Ioo 0 (R.rbar e), r < R.G e (1 - ψ r / φ r)
  ode : ∀ r ∈ Ioo 0 (R.rbar e), HasDerivAt ψ (-ψ r / (R.G e (1 - ψ r / φ r) - r)) r

/-- the whole hierarchy; `φ (m+1)` is `φ_m` of the paper and `φ 0 = 1` is `φ_{-1}` -/
structure IsLaw (R : Roc) (e : ℕ) (φ : ℕ → ℝ → ℝ) : Prop where
  base : φ 0 = fun _ => 1
  step : ∀ k, Step R e (φ k) (φ (k+1))

section
variable {R : Roc} {e : ℕ} {φ : ℕ → ℝ → ℝ}

namespace IsLaw

lemma pos (h : IsLaw R e φ) : ∀ k, ∀ r ∈ Ico 0 (R.rbar e), 0 < φ k r
  | 0, r, _ => by rw [h.base]; exact one_pos
  | k+1, r, hr => (h.step k).pos r hr

lemma nonneg (h : IsLaw R e φ) : ∀ k r, 0 ≤ r → 0 ≤ φ k r := fun k r hr => by
  rcases lt_or_ge r (R.rbar e) with h1 | h1
  · exact (h.pos k r ⟨hr, h1⟩).le
  · cases k with
    | zero => rw [h.base]; exact zero_le_one
    | succ k => exact ((h.step k).vanish r h1).ge

/-- `P_m = φ_m / φ_{m-1}`: the probability that a strike goes unchecked -/
noncomputable def P (φ : ℕ → ℝ → ℝ) (k : ℕ) (r : ℝ) : ℝ := φ (k+1) r / φ k r

lemma P_pos (h : IsLaw R e φ) (k : ℕ) {r : ℝ} (hr : r ∈ Ico 0 (R.rbar e)) : 0 < P φ k r :=
  div_pos (h.pos _ r hr) (h.pos _ r hr)

lemma P_le_one (h : IsLaw R e φ) (k : ℕ) {r : ℝ} (hr : r ∈ Ico 0 (R.rbar e)) : P φ k r ≤ 1 :=
  (div_le_one (h.pos _ r hr)).2 ((h.step k).le r hr.1)

lemma P_deriv_zero (h : IsLaw R e φ) {r : ℝ} (hr : r ∈ Ioo 0 (R.rbar e)) :
    HasDerivAt (P φ 0) (-(P φ 0 r / (R.G e (1 - P φ 0 r) - r))) r := by
  have := (h.step 0).ode r hr
  have e0 : P φ 0 = φ 1 := by funext x; simp [P, h.base]
  rw [e0]; convert this using 1
  simp [h.base, neg_div]

lemma P_deriv_succ (h : IsLaw R e φ) (k : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 (R.rbar e)) :
    HasDerivAt (P φ (k+1)) (P φ (k+1) r *
      (1 / (R.G e (1 - P φ k r) - r) - 1 / (R.G e (1 - P φ (k+1) r) - r))) r := by
  have h1 := (h.step k).ode r hr
  have h2 := (h.step (k+1)).ode r hr
  have p1 := h.pos (k+1) r ⟨hr.1.le, hr.2⟩
  have b1 := sub_pos.2 ((h.step k).burn r hr)
  have b2 := sub_pos.2 ((h.step (k+1)).burn r hr)
  refine (h2.fun_div h1 p1.ne').congr_deriv ?_
  change _ = φ (k+1+1) r / φ (k+1) r * (1 / (R.G e (1 - φ (k+1) r / φ k r) - r) -
    1 / (R.G e (1 - φ (k+1+1) r / φ (k+1) r) - r))
  generalize R.G e (1 - φ (k+1) r / φ k r) - r = x at b1 ⊢
  generalize R.G e (1 - φ (k+1+1) r / φ (k+1) r) - r = y at b2 ⊢
  generalize φ (k+1) r = u at p1 ⊢
  field_simp
  ring

lemma P_tendsto (h : IsLaw R e φ) (k : ℕ) : Tendsto (P φ k) (𝓝[>] 0) (𝓝 1) := by
  have c : ∀ k, Tendsto (φ k) (𝓝[>] 0) (𝓝 1) := by
    intro k
    cases k with
    | zero => rw [h.base]; exact tendsto_const_nhds
    | succ k =>
      have := (h.step k).cont 0 (by simp)
      unfold ContinuousWithinAt at this
      rw [(h.step k).zero] at this
      exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have := (c (k+1)).div (c k) one_ne_zero
  rw [div_one] at this; exact this

/-- if vigilance falls strictly with the budget at level `k`, level `k+1` is strictly less vigilant -/
lemma escalate_of (h : IsLaw R e φ) (k : ℕ)
    (hk : ∀ r ∈ Ioo 0 (R.rbar e), ∃ p < 0, HasDerivAt (P φ k) p r) :
    ∀ r ∈ Ioo 0 (R.rbar e), P φ k r < P φ (k+1) r := by
  have hdc : ∀ k, ContinuousOn (P φ k) (Ioo 0 (R.rbar e)) := by
    intro k r hr
    cases k with
    | zero => exact (h.P_deriv_zero hr).continuousAt.continuousWithinAt
    | succ k => exact (h.P_deriv_succ k hr).continuousAt.continuousWithinAt
  -- sign of the derivative of `P (k+1)`
  have hsign : ∀ r ∈ Ioo 0 (R.rbar e), P φ (k+1) r ≤ P φ k r →
      0 ≤ 1 / (R.G e (1 - P φ k r) - r) - 1 / (R.G e (1 - P φ (k+1) r) - r) := by
    intro r hr hle
    have b1 := sub_pos.2 ((h.step k).burn r hr)
    have hG : R.G e (1 - P φ k r) ≤ R.G e (1 - P φ (k+1) r) :=
      G_mono (by linarith) (by linarith [h.P_pos (k+1) ⟨hr.1.le, hr.2⟩])
    exact sub_nonneg.2 (one_div_le_one_div_of_le b1 (by linarith))
  -- a strict violation is impossible
  have hA : ∀ r ∈ Ioo 0 (R.rbar e), P φ k r ≤ P φ (k+1) r := by
    intro r2 hr2
    by_contra hcon; push Not at hcon
    have hall : ∀ a ∈ Ioo 0 r2, P φ (k+1) a ≤ P φ k a := by
      intro a ha
      by_contra hc; push Not at hc
      have hsub : Icc a r2 ⊆ Ioo 0 (R.rbar e) := fun x hx =>
        ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hr2.2⟩
      choose! p hp0 hp using hk
      have := stays_nonpos (D := fun x => P φ k x - P φ (k+1) x)
        (D' := fun x => p x - P φ (k+1) x *
          (1 / (R.G e (1 - P φ k x) - x) - 1 / (R.G e (1 - P φ (k+1) x) - x))) ha.2.le
        (((hdc k).mono hsub).sub ((hdc (k+1)).mono hsub)) (by linarith) ?_
      · linarith
      · intro t ht hpos
        have ht' := hsub ⟨ht.1.le, ht.2.le⟩
        refine ⟨(hp t ht').sub (h.P_deriv_succ k ht'), ?_⟩
        have := mul_nonneg (h.P_pos (k+1) ⟨ht'.1.le, ht'.2⟩).le (hsign t ht' (by linarith))
        linarith [hp0 t ht']
    have hmono : MonotoneOn (P φ (k+1)) (Ioc 0 r2) := by
      have hsub : Ioc 0 r2 ⊆ Ioo 0 (R.rbar e) := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hr2.2⟩
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 r2) ((hdc _).mono hsub) ?_ ?_ <;>
      · intro t ht; rw [interior_Ioc] at ht
        have ht' := hsub ⟨ht.1, ht.2.le⟩
        first
        | exact (h.P_deriv_succ k ht').differentiableAt.differentiableWithinAt
        | (rw [(h.P_deriv_succ k ht').deriv]
           exact mul_nonneg (h.P_pos (k+1) ⟨ht'.1.le, ht'.2⟩).le (hsign t ht' (hall t ht)))
    have : 1 ≤ P φ (k+1) r2 := by
      refine le_of_tendsto (h.P_tendsto (k+1)) ?_
      filter_upwards [Ioo_mem_nhdsGT hr2.1] with s hs
      exact hmono ⟨hs.1, hs.2.le⟩ ⟨hr2.1, le_rfl⟩ hs.2.le
    linarith [h.P_le_one k ⟨hr2.1.le, hr2.2⟩]
  intro r hr
  refine lt_of_le_of_ne (hA r hr) fun heq => ?_
  -- equality at `r` would force a violation just left of `r`
  obtain ⟨p, hp0, hp⟩ := hk r hr
  have hd := (h.P_deriv_succ k hr).sub hp
  rw [← heq, sub_self, mul_zero, zero_sub] at hd
  have hmin : IsLocalMin (fun x => P φ (k+1) x - P φ k x) r := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    rw [← heq, sub_self]; linarith [hA x hx]
  have := hmin.hasDerivAt_eq_zero hd
  linarith

lemma P_strict (h : IsLaw R e φ) : ∀ k, ∀ r ∈ Ioo 0 (R.rbar e), ∃ p < 0, HasDerivAt (P φ k) p r
  | 0, r, hr => ⟨_, by
      have := h.P_pos 0 ⟨hr.1.le, hr.2⟩
      have := sub_pos.2 ((h.step 0).burn r hr)
      exact neg_lt_zero.2 (div_pos ‹_› this), h.P_deriv_zero hr⟩
  | k+1, r, hr => ⟨_, by
      have hlt := h.escalate_of k (h.P_strict k) r hr
      have p1 := h.P_pos (k+1) ⟨hr.1.le, hr.2⟩
      have p0 := h.P_pos k ⟨hr.1.le, hr.2⟩
      have p1' := h.P_le_one (k+1) ⟨hr.1.le, hr.2⟩
      have b2 := sub_pos.2 ((h.step (k+1)).burn r hr)
      have hG : R.G e (1 - P φ (k+1) r) < R.G e (1 - P φ k r) :=
        G_strict (by linarith) (by linarith) (by linarith)
      exact mul_neg_of_pos_of_neg p1 (sub_neg.2 (one_div_lt_one_div_of_lt b2 (by linarith))),
      h.P_deriv_succ k hr⟩

/-- **Theorem 1 (iii)**, escalation: `P_0 < P_1 < …`, so a defender with less buffer left checks harder -/
theorem escalation (h : IsLaw R e φ) (k : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 (R.rbar e)) :
    P φ k r < P φ (k+1) r := h.escalate_of k (h.P_strict k) r hr

/-- **Theorem 1 (iii)**: each `P_j` is strictly decreasing in the budget -/
theorem P_strictAnti (h : IsLaw R e φ) (k : ℕ) : StrictAntiOn (P φ k) (Ioo 0 (R.rbar e)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
  · intro r hr; obtain ⟨p, _, hp⟩ := h.P_strict k r hr; exact hp.continuousAt.continuousWithinAt
  · intro r hr; rw [interior_Ioo] at hr
    obtain ⟨p, h0, hp⟩ := h.P_strict k r hr; rw [hp.deriv]; exact h0

/-- supporting lines -/
lemma tangent (h : IsLaw R e φ) (k : ℕ) {r s : ℝ} (hr : r ∈ Ioo 0 (R.rbar e)) (hs : 0 ≤ s) :
    φ (k+1) r + -φ (k+1) r / (R.G e (1 - P φ k r) - r) * (s - r) ≤ φ (k+1) s := by
  have S := h.step k
  set I := Ioo 0 (R.rbar e)
  set a : ℝ → ℝ := fun r => R.G e (1 - P φ k r) with ha
  have hpos : ∀ x ∈ I, 0 < φ (k+1) x := fun x hx => S.pos x ⟨hx.1.le, hx.2⟩
  have hD : ∀ x ∈ I, 0 < a x - x := fun x hx => sub_pos.2 (S.burn x hx)
  have hde : ∀ x ∈ I, HasDerivAt (φ (k+1)) (-φ (k+1) x / (a x - x)) x := S.ode
  have hamono : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → a x ≤ a y := fun x hx y hy hxy =>
    G_mono (by linarith [(h.P_strictAnti k).antitoneOn hx hy hxy]) (by linarith [h.P_pos k ⟨hy.1.le, hy.2⟩])
  -- `(a - r)/φ` is non-decreasing
  have hq : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → (a x - x) / φ (k+1) x ≤ (a y - y) / φ (k+1) y := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ I := fun z hz => ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
    have hder : ∀ z ∈ I, HasDerivAt (fun z => (z - a y) / φ (k+1) z)
        ((a z - a y) / ((a z - z) * φ (k+1) z)) z := by
      intro z hz
      refine (((hasDerivAt_id z).sub_const (a y)).fun_div (hde z hz) (hpos z hz).ne').congr_deriv ?_
      have h1 := hD z hz; have h2 := hpos z hz
      obtain ⟨D, hD'⟩ : ∃ D, a z = z + D := ⟨a z - z, by ring⟩
      rw [hD', add_sub_cancel_left] at h1
      rw [hD', add_sub_cancel_left]
      simp only [id]
      generalize φ (k+1) z = u at h2 ⊢
      field_simp
      ring
    have hanti : AntitoneOn (fun z => (z - a y) / φ (k+1) z) (Icc x y) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x y)
        (fun z hz => (hder z (hsub hz)).continuousAt.continuousWithinAt) ?_ ?_ <;>
      · intro z hz; rw [interior_Icc] at hz
        have hz' := hsub ⟨hz.1.le, hz.2.le⟩
        first
        | exact (hder z hz').differentiableAt.differentiableWithinAt
        | (rw [(hder z hz').deriv]
           exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hamono z hz' y hy hz.2.le))
             (mul_pos (hD z hz') (hpos z hz')).le)
    have h1 := hanti (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) hxy
    simp only at h1
    have h2 : (a x - x) / φ (k+1) x ≤ (a y - x) / φ (k+1) x :=
      div_le_div_of_nonneg_right (by linarith [hamono x hx y hy hxy]) (hpos x hx).le
    have h3 : (y - a y) / φ (k+1) y = -((a y - y) / φ (k+1) y) := by ring
    have h4 : (x - a y) / φ (k+1) x = -((a y - x) / φ (k+1) x) := by ring
    rw [h3, h4] at h1; linarith
  have hconv : ConvexOn ℝ (Icc 0 (R.rbar e)) (φ (k+1)) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (S.cont.mono Icc_subset_Ici_self) ?_ ?_
    · intro x hx; rw [interior_Icc] at hx; exact (hde x hx).differentiableAt.differentiableWithinAt
    · intro x hx y hy hxy; rw [interior_Icc] at hx hy
      rw [(hde x hx).deriv, (hde y hy).deriv]
      have e1 : ∀ z ∈ I, -φ (k+1) z / (a z - z) = -(1 / ((a z - z) / φ (k+1) z)) := fun z _ => by
        rw [one_div_div]; ring
      rw [e1 x hx, e1 y hy]
      exact neg_le_neg (one_div_le_one_div_of_le (div_pos (hD x hx) (hpos x hx)) (hq x hx y hy hxy))
  have hin : ∀ s ∈ Icc 0 (R.rbar e), φ (k+1) r + -φ (k+1) r / (a r - r) * (s - r) ≤ φ (k+1) s := by
    intro s hs
    have hr' : r ∈ Icc 0 (R.rbar e) := ⟨hr.1.le, hr.2.le⟩
    rcases lt_trichotomy r s with h1 | h1 | h1
    · have := hconv.le_slope_of_hasDerivAt hr' hs h1 (hde r hr)
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 h1)] at this; linarith
    · subst h1; simp
    · have := hconv.slope_le_of_hasDerivAt hs hr' h1 (hde r hr)
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 h1)] at this; linarith
  rcases le_total s (R.rbar e) with h1 | h1
  · exact hin s ⟨hs, h1⟩
  · have h2 := hin (R.rbar e) ⟨rbar_pos.le, le_rfl⟩
    rw [S.vanish _ le_rfl] at h2; rw [S.vanish _ h1]
    have : -φ (k+1) r / (a r - r) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hpos r hr).le) (hD r hr).le
    refine le_trans ?_ h2
    simp only [ha] at *; nlinarith

/-- **Theorem 1 (iv)**: `φ_m` (extended by 0) is convex -/
theorem convex (h : IsLaw R e φ) (k : ℕ) : ConvexOn ℝ (Ici 0) (φ (k+1)) := by
  refine ⟨convex_Ici 0, fun x hx y hy s t hs ht hst => ?_⟩
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  simp only [smul_eq_mul]
  have hz0 : 0 ≤ s*x + t*y := by positivity
  rcases hz0.eq_or_lt with h0 | h0
  · have a1 : s * x = 0 := by nlinarith [mul_nonneg hs hx', mul_nonneg ht hy']
    have a2 : t * y = 0 := by nlinarith [mul_nonneg hs hx', mul_nonneg ht hy']
    have z := (h.step k).zero
    rw [← h0, z]
    have b1 : s * φ (k+1) x = s := by
      rcases mul_eq_zero.1 a1 with c | c <;> simp [c, z]
    have b2 : t * φ (k+1) y = t := by
      rcases mul_eq_zero.1 a2 with c | c <;> simp [c, z]
    linarith
  · rcases lt_or_ge (s*x+t*y) (R.rbar e) with h1 | h1
    · have t1 := mul_le_mul_of_nonneg_left (h.tangent k ⟨h0, h1⟩ hx') hs
      have t2 := mul_le_mul_of_nonneg_left (h.tangent k ⟨h0, h1⟩ hy') ht
      set c := -φ (k+1) (s*x+t*y) / (R.G e (1 - P φ k (s*x+t*y)) - (s*x+t*y))
      have ht' : t = 1 - s := by linarith
      subst ht'; nlinarith
    · rw [(h.step k).vanish _ h1]
      exact add_nonneg (mul_nonneg hs (h.nonneg _ _ hx')) (mul_nonneg ht (h.nonneg _ _ hy'))

/-- **Theorem 2, lower bound**, for every horizon, budget, buffer, detector and protection radius
(`val (m+1) = V_m`, and the case `k = 0` is the terminal loss). -/
theorem lower_bound (h : IsLaw R e φ) : ∀ k n b : ℕ,
    ((n + 1 - k : ℕ) : ℝ) * φ k (b / ((n + 1 - k : ℕ) : ℝ)) ≤ val R e (fun n => (n:ℝ)) k n b
  | 0, n, b => by simp [h.base]
  | k+1, 0, b => by simp
  | k+1, n+1, 0 => by
      have := val_no_budget (R := R) (e := e) k (n+1)
      rw [this, Nat.add_sub_add_right]
      simp [(h.step k).zero]
  | k+1, n+1, b+1 => by
      have hℓ : ∀ n : ℕ, (0:ℝ) ≤ n := fun n => by positivity
      rw [Nat.add_sub_add_right]
      set N := n + 1 - k with hN
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0]; simpa using val_nonneg (R := R) (e := e) hℓ (k+1) (n+1) (b+1)
      have hNr : (0:ℝ) < N := by exact_mod_cast h0
      set r := ((b+1:ℕ):ℝ) / N with hr
      rcases le_or_gt (R.rbar e) r with h1 | h1
      · rw [(h.step k).vanish r h1, mul_zero]; exact val_nonneg hℓ _ _ _
      have hb0 : (0:ℝ) ≤ b := by positivity
      have he0 : (0:ℝ) ≤ e := by positivity
      have hr0 : 0 < r := by rw [hr]; positivity
      have hrI : r ∈ Ioo 0 (R.rbar e) := ⟨hr0, h1⟩
      have hrN : r * N = b + 1 := by rw [hr, div_mul_cancel₀ _ hNr.ne']; push_cast; ring
      -- the clock is long enough for a full protected block
      have hlong : (e:ℝ) + 1 < N := by
        have h2 := rbar_le (R := R) (e := e)
        have h3 : (1 + (e:ℝ)) * r < 1 := by nlinarith
        nlinarith
      have hlongN : e + 1 < N := by exact_mod_cast hlong
      have p1 := h.pos (k+1) r ⟨hr0.le, h1⟩
      have p0 := h.pos k r ⟨hr0.le, h1⟩
      have hD := sub_pos.2 ((h.step k).burn r hrI)
      have hP0 := h.P_pos k ⟨hr0.le, h1⟩
      have hP1 := h.P_le_one k ⟨hr0.le, h1⟩
      change 0 < R.G e (1 - P φ k r) - r at hD
      set a := R.G e (1 - P φ k r) with ha
      set s := φ (k+1) r / (a - r) with hs
      have hs0 : 0 < s := div_pos p1 hD
      have hsD : φ (k+1) r = s * (a - r) := by rw [hs, div_mul_cancel₀ _ hD.ne']
      -- supporting plane of the homogeneous extension
      have plane : ∀ M β : ℕ, 0 < M →
          M * φ (k+1) r - s * (β - r * M) ≤ M * φ (k+1) (β / M) := by
        intro M β hM
        have hMr : (0:ℝ) < M := by exact_mod_cast hM
        have := mul_le_mul_of_nonneg_left (h.tangent k hrI (div_nonneg (hℓ β) hMr.le)) hMr.le
        rw [neg_div, ← ha, ← hs] at this
        have e1 : (M:ℝ) * (φ (k+1) r + -s * (β / M - r)) = M * φ (k+1) r - s * (β - r * M) := by
          field_simp; ring
        rwa [e1] at this
      have iA := h.lower_bound k n (b+1)
      have iW := h.lower_bound (k+1) n (b+1)
      have iC := h.lower_bound (k+1) (n-e) b
      have eW : n + 1 - (k+1) = N - 1 := by omega
      have eC : n - e + 1 - (k+1) = N - 1 - e := by omega
      rw [← hN, ← hr] at iA
      rw [eW] at iW
      rw [eC] at iC
      have pW := (plane (N-1) (b+1) (by omega)).trans iW
      have pC := (plane (N-1-e) b (by omega)).trans iC
      have cW : ((N-1:ℕ):ℝ) = N - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ N)]; ring
      have cC : ((N-1-e:ℕ):ℝ) = N - 1 - e := by
        rw [Nat.cast_sub (by omega : e ≤ N-1), cW]
      rw [cW] at pW
      rw [cC] at pC
      push_cast at pW
      have pW' : N * φ (k+1) r - s * a ≤ val R e (fun n => (n:ℝ)) (k+1) n (b+1) := by
        refine le_trans (le_of_eq ?_) pW
        rw [hsD]; linear_combination (-s) * hrN
      have pC' : N * φ (k+1) r + s * (1 - (e+1) * a) ≤ val R e (fun n => (n:ℝ)) (k+1) (n-e) b := by
        refine le_trans (le_of_eq ?_) pC
        rw [hsD]; linear_combination (-s) * hrN
      obtain ⟨q, hq, hv⟩ := val_attained (R := R) (e := e) (ℓ := fun n => (n:ℝ)) k n b
      rw [hv]
      rcases le_or_gt (R.g (1 - P φ k r)) q with hqg | hqg
      · -- enough checking: waiting already costs the claimed value
        refine le_max_of_le_right ?_
        have hG := G_inv (R := R) (e := e) (by linarith : 1 - P φ k r ≤ 1) hqg
        rw [← ha] at hG
        have h1 := mul_le_mul_of_nonneg_left pW' (sub_nonneg.2 hq.2)
        have h2 := mul_le_mul_of_nonneg_left pC' hq.1
        have h3 := mul_le_mul_of_nonneg_left hG hs0.le
        nlinarith
      · -- too little checking: striking costs more
        refine le_max_of_le_left ?_
        have hf : R.f q < 1 - P φ k r := by
          by_contra hc; push Not at hc
          exact absurd (R.g_le hq hc) (not_le.2 hqg)
        have h1 : N * φ (k+1) r = P φ k r * (N * φ k r) := by unfold P; field_simp
        rw [h1]
        exact mul_le_mul (by linarith) iA (mul_nonneg hNr.le p0.le) (by linarith)
termination_by k n _ => (k, n)
decreasing_by all_goals simp_wf; omega
end IsLaw
end
end PacingLaw
