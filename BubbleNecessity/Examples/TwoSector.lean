import BubbleNecessity.Examples.LogUtility

/-!
# Two-sector growth economy with land (Proposition 2 of HT)

Each period the young supply one unit of labor; the initial old own one unit of land. Sector 1
produces `G_1^t H`, sector 2 produces `G_2^t H^α X^{1-α}` from labor `H` and land `X`. Firms
maximize profits at wage `w_t` and land rent `r_t`; the young have utility
`(1 - β) log y + β log z` and buy the land (`x_t = 1`); the labor market clears.

`proposition_2`: if `0 < G_2 < G_1`, an equilibrium exists, every equilibrium has `w_t = G_1^t`
and land price `P_t = β G_1^t`, and land has a bubble.
-/

open Real Set Filter

namespace BubbleNecessity

/-- The two-sector economy of §3.2 of HT. -/
structure TwoSectorEconomy where
  β : ℝ
  α : ℝ
  G1 : ℝ
  G2 : ℝ
  β_pos : 0 < β
  β_lt_one : β < 1
  α_pos : 0 < α
  α_lt_one : α < 1
  G2_pos : 0 < G2
  G2_lt_G1 : G2 < G1

namespace TwoSectorEconomy

variable (E : TwoSectorEconomy)

/-- Profit of sector 1 with labor `H` at wage `w`. -/
def profit1 (t : ℕ) (w H : ℝ) : ℝ := E.G1 ^ t * H - w * H

/-- Profit of sector 2 with labor `H` and land `X` at wage `w` and rent `r`. -/
noncomputable def profit2 (t : ℕ) (w r H X : ℝ) : ℝ :=
  E.G2 ^ t * (H ^ E.α * X ^ (1 - E.α)) - w * H - r * X

/-- Competitive equilibrium (land price `P`, rent `r`, wage `w`, labor allocation `H1, H2`). -/
structure IsEquilibrium (P r w H1 H2 : ℕ → ℝ) : Prop where
  H1_nonneg : ∀ t, 0 ≤ H1 t
  H2_nonneg : ∀ t, 0 ≤ H2 t
  labor : ∀ t, H1 t + H2 t = 1
  firm1 : ∀ t, ∀ H, 0 ≤ H → E.profit1 t (w t) H ≤ E.profit1 t (w t) (H1 t)
  firm2 : ∀ t, ∀ H X, 0 ≤ H → 0 ≤ X →
    E.profit2 t (w t) (r t) H X ≤ E.profit2 t (w t) (r t) (H2 t) 1
  young : ∀ t, IsLogOptimal E.β (w t) (P t) (P (t + 1) + r (t + 1)) 1

lemma G1_pos : 0 < E.G1 := E.G2_pos.trans E.G2_lt_G1

lemma pow_G2_le (t : ℕ) : E.G2 ^ t ≤ E.G1 ^ t :=
  pow_le_pow_left₀ E.G2_pos.le E.G2_lt_G1.le t

variable {E} {P r w H1 H2 : ℕ → ℝ}

lemma wage_ge (hE : E.IsEquilibrium P r w H1 H2) (t : ℕ) : E.G1 ^ t ≤ w t := by
  by_contra h
  push Not at h
  have := hE.firm1 t (H1 t + 1) (by linarith [hE.H1_nonneg t])
  simp only [profit1] at this
  nlinarith

lemma wage_eq (hE : E.IsEquilibrium P r w H1 H2) (t : ℕ) (hH : 0 < H1 t) : w t = E.G1 ^ t := by
  refine le_antisymm ?_ (wage_ge hE t)
  by_contra h
  push Not at h
  have := hE.firm1 t 0 le_rfl
  simp only [profit1] at this
  nlinarith

/-- Sector 2 uses labor (Inada condition). -/
lemma H2_pos (hE : E.IsEquilibrium P r w H1 H2) (t : ℕ) : 0 < H2 t := by
  rcases eq_or_lt_of_le (hE.H2_nonneg t) with h | h
  swap; · exact h
  exfalso
  have hw : 0 < w t := (pow_pos E.G1_pos t).trans_le (wage_ge hE t)
  have hg : 0 < E.G2 ^ t := pow_pos E.G2_pos t
  have hα1 : 0 < 1 - E.α := by linarith [E.α_lt_one]
  set ε := (E.G2 ^ t / (2 * w t)) ^ (1 / (1 - E.α)) with hε
  have hε0 : 0 < ε := rpow_pos_of_pos (by positivity) _
  have hε1 : ε ^ (1 - E.α) = E.G2 ^ t / (2 * w t) := by
    rw [hε, ← rpow_mul (by positivity), one_div_mul_cancel hα1.ne', rpow_one]
  have hεα : ε = ε ^ (1 - E.α) * ε ^ E.α := by
    rw [← rpow_add hε0, sub_add_cancel, rpow_one]
  have hpos : 0 < ε ^ E.α := rpow_pos_of_pos hε0 _
  have := hE.firm2 t ε 1 hε0.le zero_le_one
  simp only [profit2, ← h, zero_rpow E.α_pos.ne', one_rpow, zero_mul, mul_one, sub_zero,
    mul_zero] at this
  have hwε : w t * ε = E.G2 ^ t / 2 * ε ^ E.α := by
    conv_lhs => rw [hεα, hε1]
    field_simp
  nlinarith

/-- First-order conditions of sector 2. -/
lemma foc2 (hE : E.IsEquilibrium P r w H1 H2) (t : ℕ) :
    w t = E.α * E.G2 ^ t * H2 t ^ (E.α - 1) ∧ r t = (1 - E.α) * E.G2 ^ t * H2 t ^ E.α := by
  have hH := H2_pos hE t
  constructor
  · -- labor
    have hmax : IsLocalMax (fun H => E.profit2 t (w t) (r t) H 1) (H2 t) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hH) fun H hH' => hE.firm2 t H 1 (le_of_lt hH') zero_le_one
    have hd : HasDerivAt (fun H => E.profit2 t (w t) (r t) H 1)
        (E.G2 ^ t * (E.α * H2 t ^ (E.α - 1)) - w t) (H2 t) := by
      have h1 := ((hasDerivAt_rpow_const (p := E.α) (Or.inl hH.ne')).const_mul (E.G2 ^ t)).sub
        ((hasDerivAt_id (H2 t)).const_mul (w t))
      have h2 := h1.sub_const (r t * 1)
      convert h2 using 1
      · funext H; simp [profit2]
      · simp
    have := hmax.hasDerivAt_eq_zero hd
    linarith
  · -- land
    have hmax : IsLocalMax (fun X => E.profit2 t (w t) (r t) (H2 t) X) 1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds one_pos) fun X hX =>
        hE.firm2 t (H2 t) X (hE.H2_nonneg t) (le_of_lt hX)
    have hd : HasDerivAt (fun X => E.profit2 t (w t) (r t) (H2 t) X)
        (E.G2 ^ t * (H2 t ^ E.α * ((1 - E.α) * 1 ^ (1 - E.α - 1))) - r t) 1 := by
      have h1 := ((((hasDerivAt_rpow_const (p := 1 - E.α) (Or.inl one_ne_zero)).const_mul
        (H2 t ^ E.α)).const_mul (E.G2 ^ t)).sub_const (w t * H2 t)).sub
        ((hasDerivAt_id (1 : ℝ)).const_mul (r t))
      convert h1 using 1
      · funext X; simp only [profit2, id, Pi.sub_apply]
      · simp
    have := hmax.hasDerivAt_eq_zero hd
    simp only [one_rpow, mul_one] at this
    linarith

/-- Sector 1 is active, so `w_t = G_1^t`. -/
lemma wage_eq_G1 (hE : E.IsEquilibrium P r w H1 H2) (t : ℕ) : w t = E.G1 ^ t := by
  rcases eq_or_lt_of_le (hE.H1_nonneg t) with h | h
  · exfalso
    have hH2 : H2 t = 1 := by have := hE.labor t; rw [← h] at this; linarith
    have hw := (foc2 hE t).1
    rw [hH2, one_rpow, mul_one] at hw
    have h1 := wage_ge hE t
    have h2 := E.pow_G2_le t
    have h3 : E.α * E.G2 ^ t < E.G2 ^ t := by
      have := pow_pos E.G2_pos t
      nlinarith [E.α_lt_one]
    linarith
  · exact wage_eq hE t h

/-- **Proposition 2 of HT.** If `G_1 > G_2`, an equilibrium exists; in every equilibrium
`w_t = G_1^t` and the land price is `P_t = β G_1^t`; and land has a bubble. -/
theorem proposition_2 :
    (∃ P r w H1 H2 : ℕ → ℝ, E.IsEquilibrium P r w H1 H2) ∧
      ∀ P r w H1 H2 : ℕ → ℝ, E.IsEquilibrium P r w H1 H2 →
        (∀ t, w t = E.G1 ^ t ∧ P t = E.β * E.G1 ^ t) ∧ IsBubbly r P := by
  have hα1 : 0 < 1 - E.α := by linarith [E.α_lt_one]
  have hq0 : 0 < E.G2 / E.G1 := div_pos E.G2_pos E.G1_pos
  have hq1 : E.G2 / E.G1 < 1 := (div_lt_one E.G1_pos).2 E.G2_lt_G1
  -- every equilibrium
  have hall : ∀ P r w H1 H2 : ℕ → ℝ, E.IsEquilibrium P r w H1 H2 →
      (∀ t, w t = E.G1 ^ t ∧ P t = E.β * E.G1 ^ t) ∧ IsBubbly r P := by
    intro P r w H1 H2 hE
    have hw := wage_eq_G1 hE
    have hP : ∀ t, P t = E.β * E.G1 ^ t := fun t => by
      have hR : 0 < P (t + 1) + r (t + 1) := by have := (hE.young t).2.1; linarith
      have := (isLogOptimal_one_iff E.β_pos E.β_lt_one (by rw [hw]; exact pow_pos E.G1_pos t)
        hR).1 (hE.young t)
      rw [this, hw]
    refine ⟨fun t => ⟨hw t, hP t⟩, ?_⟩
    have hPpos : ∀ t, 0 < P t := fun t => by rw [hP]; exact mul_pos E.β_pos (pow_pos E.G1_pos t)
    have hr0 : ∀ t, 0 ≤ r t := fun t => by
      rw [(foc2 hE t).2]
      exact mul_nonneg (mul_nonneg hα1.le (pow_pos E.G2_pos t).le)
        (rpow_nonneg (hE.H2_nonneg t) _)
    have hrle : ∀ t, r t / P t ≤ (1 - E.α) / E.β * (E.G2 / E.G1) ^ t := fun t => by
      have hH1 : H2 t ≤ 1 := by linarith [hE.labor t, hE.H1_nonneg t]
      have hHα : H2 t ^ E.α ≤ 1 := rpow_le_one (hE.H2_nonneg t) hH1 E.α_pos.le
      have h1 : 0 < E.G1 ^ t := pow_pos E.G1_pos t
      have h2 : 0 < E.G2 ^ t := pow_pos E.G2_pos t
      calc r t / P t = (1 - E.α) / E.β * (E.G2 ^ t / E.G1 ^ t) * H2 t ^ E.α := by
            rw [(foc2 hE t).2, hP]; field_simp
        _ ≤ (1 - E.α) / E.β * (E.G2 ^ t / E.G1 ^ t) * 1 :=
            mul_le_mul_of_nonneg_left hHα (by have := E.β_pos; positivity)
        _ = (1 - E.α) / E.β * (E.G2 / E.G1) ^ t := by rw [div_pow, mul_one]
    have hs : Summable fun t => r t / P t :=
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left _).of_nonneg_of_le
        (fun t => div_nonneg (hr0 t) (hPpos t).le) hrle
    exact isBubbly_of_summable hr0 hPpos hs
  refine ⟨?_, hall⟩
  -- existence: `H_{2t} = (α (G_2/G_1)^t)^{1/(1-α)}`
  set b : ℕ → ℝ := fun t => E.α * (E.G2 / E.G1) ^ t with hb
  have hb0 : ∀ t, 0 < b t := fun t => mul_pos E.α_pos (pow_pos hq0 t)
  have hb1 : ∀ t, b t < 1 := fun t => by
    have : (E.G2 / E.G1) ^ t ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have := mul_le_mul_of_nonneg_left this E.α_pos.le
    simp only [hb]
    linarith [E.α_lt_one]
  set h : ℕ → ℝ := fun t => b t ^ (1 / (1 - E.α)) with hh
  have hh0 : ∀ t, 0 < h t := fun t => rpow_pos_of_pos (hb0 t) _
  have hh1 : ∀ t, h t < 1 := fun t => rpow_lt_one (hb0 t).le (hb1 t) (by positivity)
  have hhpow : ∀ t, h t ^ (1 - E.α) = b t := fun t => by
    simp only [hh]
    rw [← rpow_mul (hb0 t).le, one_div_mul_cancel hα1.ne', rpow_one]
  have hwage : ∀ t, E.α * E.G2 ^ t * h t ^ (E.α - 1) = E.G1 ^ t := fun t => by
    rw [show E.α - 1 = -(1 - E.α) by ring, rpow_neg (hh0 t).le, hhpow, hb]
    simp only
    rw [div_pow]
    have := pow_pos E.G1_pos t
    have := pow_pos E.G2_pos t
    have := E.α_pos
    field_simp
  refine ⟨fun t => E.β * E.G1 ^ t, fun t => (1 - E.α) * E.G2 ^ t * h t ^ E.α,
    fun t => E.G1 ^ t, fun t => 1 - h t, h, ⟨fun t => by linarith [hh1 t],
    fun t => (hh0 t).le, fun t => by ring, fun t H _ => by simp [profit1], ?_, fun t => ?_⟩⟩
  · intro t H X hH hX
    -- zero profit at `(h, 1)`, and `G_2^t H^α X^{1-α} ≤ w H + r X` by weighted AM-GM
    have hzero : E.profit2 t (E.G1 ^ t) ((1 - E.α) * E.G2 ^ t * h t ^ E.α) (h t) 1 = 0 := by
      simp only [profit2, one_rpow, mul_one]
      rw [← hwage t, mul_assoc (E.α * E.G2 ^ t), ← rpow_add_one (hh0 t).ne', sub_add_cancel]
      ring
    rw [hzero]
    simp only [profit2]
    have hamgm := geom_mean_le_arith_mean2_weighted E.α_pos.le hα1.le
      (div_nonneg hH (hh0 t).le) hX (by ring : E.α + (1 - E.α) = 1)
    rw [div_rpow hH (hh0 t).le] at hamgm
    have hhα : 0 < h t ^ E.α := rpow_pos_of_pos (hh0 t) _
    have key : H ^ E.α * X ^ (1 - E.α) ≤
        h t ^ E.α * (E.α * (H / h t) + (1 - E.α) * X) := by
      have := mul_le_mul_of_nonneg_left hamgm hhα.le
      rw [show h t ^ E.α * (H ^ E.α / h t ^ E.α * X ^ (1 - E.α)) =
        H ^ E.α * X ^ (1 - E.α) by field_simp] at this
      exact this
    have hw' : E.G1 ^ t * H = E.G2 ^ t * (h t ^ E.α * (E.α * (H / h t))) := by
      rw [← hwage t, show E.α - 1 = E.α + (-1) by ring, rpow_add (hh0 t), rpow_neg_one]
      field_simp
    have := mul_le_mul_of_nonneg_left key (pow_pos E.G2_pos t).le
    nlinarith
  · have hR : 0 < E.β * E.G1 ^ (t + 1) + (1 - E.α) * E.G2 ^ (t + 1) * h (t + 1) ^ E.α :=
      add_pos_of_pos_of_nonneg (mul_pos E.β_pos (pow_pos E.G1_pos _))
        (mul_nonneg (mul_nonneg hα1.le (pow_pos E.G2_pos _).le) (rpow_nonneg (hh0 _).le _))
    exact (isLogOptimal_one_iff E.β_pos E.β_lt_one (pow_pos E.G1_pos t) hR).2 rfl

end TwoSectorEconomy

end BubbleNecessity
