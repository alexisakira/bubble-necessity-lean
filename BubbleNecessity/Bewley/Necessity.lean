import BubbleNecessity.Bewley.Model

/-!
# Bubble necessity in the Bewley model with preference shocks (corrected Theorem 5 of HT)

Note, Theorem 1 (`thm:bewley2`). Suppose `F(θ) > 0` for all `θ > θ_L` and
`A_{t+1} / A_t → G^γ` with `G > 0`. If `G^γ θ_L / (β E[θ]) < G_d < G`, there are `m > 0` and
`T` such that every equilibrium satisfies `P_t ≥ m A_t^{1/γ}` for `t ≥ T`. In particular, all
equilibria are asymptotically bubbly.

Main results:
* `BewleyEconomy.liq_θL`, `BewleyEconomy.one_le_liq`, `BewleyEconomy.continuousOn_liq`:
  `ℛ(θ_L) = E[θ] / θ_L`, `ℛ ≥ 1`, and `ℛ` is continuous on `[θ_L, θ_H]`.
* `BewleyEconomy.g_nonneg`, `BewleyEconomy.continuousOn_g`, `BewleyEconomy.g_pos`:
  `g ≥ 0`, `g` is continuous on `[θ_L, θ_H]`, and `g(θ̄) > 0` for `θ̄ > θ_L`.
* `BewleyEconomy.bubble_necessity`: the theorem.
-/

open Set Filter Topology MeasureTheory

namespace BubbleNecessity

namespace BewleyEconomy

variable (E : BewleyEconomy)

/-! ## The liquidity premium `ℛ` and the function `g` -/

lemma integrable_liq {θbar : ℝ} (hθ : 0 < θbar) :
    Integrable (fun θ => max 1 (θ / θbar)) E.μ := by
  refine Integrable.of_bound ?_ (max 1 (E.θH / θbar)) ?_
  · exact (continuous_const.max (continuous_id.div_const _)).aestronglyMeasurable
  · filter_upwards [E.ae_mem] with θ hθm
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left zero_le_one)]
    exact max_le_max le_rfl (div_le_div_of_nonneg_right hθm.2 hθ.le)

lemma liq_nonneg (θbar : ℝ) : 0 ≤ E.liq θbar :=
  integral_nonneg fun _ => le_max_of_le_left zero_le_one

/-- `ℛ(θ̄) ≥ 1`. -/
lemma one_le_liq {θbar : ℝ} (hθ : 0 < θbar) : 1 ≤ E.liq θbar := by
  have := integral_mono_ae (integrable_const (1 : ℝ)) (E.integrable_liq hθ)
    (Eventually.of_forall fun θ => le_max_left 1 (θ / θbar))
  have h1 : (1 : ℝ) ≤ ∫ θ, max 1 (θ / θbar) ∂E.μ := by simpa using this
  exact h1

/-- `ℛ(θ_L) = E[θ] / θ_L`. -/
lemma liq_θL : E.liq E.θL = E.meanθ / E.θL := by
  unfold liq meanθ
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [E.ae_mem] with θ hθ
  apply max_eq_right
  rw [le_div_iff₀ E.θL_pos]
  linarith [hθ.1]

/-- `ℛ` is continuous on `[θ_L, θ_H]` (dominated convergence). -/
lemma continuousOn_liq : ContinuousOn E.liq (Icc E.θL E.θH) := by
  have hθL := E.θL_pos
  apply continuousOn_of_dominated (bound := fun _ => max 1 (E.θH / E.θL))
  · intro θbar _
    exact (continuous_const.max (continuous_id.div_const _)).aestronglyMeasurable
  · intro θbar hθbar
    filter_upwards [E.ae_mem] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left zero_le_one)]
    exact max_le_max le_rfl
      (div_le_div₀ (hθL.le.trans (hθ.1.trans hθ.2)) hθ.2 hθL hθbar.1)
  · exact integrable_const _
  · exact Eventually.of_forall fun θ => continuousOn_const.sup
      (continuousOn_const.div continuousOn_id fun x hx => (hθL.trans_le hx.1).ne')

lemma integrable_g {θbar : ℝ} (hθ : 0 ≤ θbar) :
    Integrable (fun θ => max 0 (θbar ^ (1 / E.γ) - θ ^ (1 / E.γ))) E.μ := by
  have hp : 0 ≤ 1 / E.γ := (one_div_pos.2 E.γ_pos).le
  refine Integrable.of_bound ?_ (θbar ^ (1 / E.γ)) ?_
  · exact (continuous_const.max (continuous_const.sub
      (Real.continuous_rpow_const hp))).aestronglyMeasurable
  · filter_upwards [E.ae_mem] with θ hθm
    have h0 : 0 ≤ θ ^ (1 / E.γ) := Real.rpow_nonneg (E.θL_pos.le.trans hθm.1) _
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (Real.rpow_nonneg hθ _) (by linarith)

/-- `g ≥ 0`. -/
lemma g_nonneg (θbar : ℝ) : 0 ≤ E.g θbar :=
  mul_nonneg (Real.rpow_nonneg (E.liq_nonneg _) _) (integral_nonneg fun _ => le_max_left _ _)

/-- `g` is continuous on `[θ_L, θ_H]` (dominated convergence). -/
lemma continuousOn_g : ContinuousOn E.g (Icc E.θL E.θH) := by
  have hθL := E.θL_pos
  have hp : 0 ≤ 1 / E.γ := (one_div_pos.2 E.γ_pos).le
  have h1 : ContinuousOn (fun θbar => E.liq θbar ^ (1 / E.γ)) (Icc E.θL E.θH) :=
    E.continuousOn_liq.rpow_const fun _ _ => Or.inr hp
  have h2 : ContinuousOn (fun θbar => ∫ θ, max 0 (θbar ^ (1 / E.γ) - θ ^ (1 / E.γ)) ∂E.μ)
      (Icc E.θL E.θH) := by
    apply continuousOn_of_dominated (bound := fun _ => E.θH ^ (1 / E.γ))
    · intro θbar _
      exact (continuous_const.max (continuous_const.sub
        (Real.continuous_rpow_const hp))).aestronglyMeasurable
    · intro θbar hθbar
      filter_upwards [E.ae_mem] with θ hθ
      have h0 : 0 ≤ θ ^ (1 / E.γ) := Real.rpow_nonneg (hθL.le.trans hθ.1) _
      have h3 : θbar ^ (1 / E.γ) ≤ E.θH ^ (1 / E.γ) :=
        Real.rpow_le_rpow (hθL.le.trans hθbar.1) hθbar.2 hp
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (Real.rpow_nonneg (hθL.le.trans (E.θL_lt_θH.le)) _) (by linarith)
    · exact integrable_const _
    · exact Eventually.of_forall fun θ => (continuous_const.max
        ((Real.continuous_rpow_const hp).sub continuous_const)).continuousOn
  exact h1.mul h2

/-- If `F(θ) > 0` for all `θ > θ_L`, then `g(θ̄) > 0` for `θ̄ > θ_L`. -/
lemma g_pos (hF : ∀ θ > E.θL, 0 < E.μ (Iic θ)) {θbar : ℝ} (h : E.θL < θbar) :
    0 < E.g θbar := by
  have hθL := E.θL_pos
  have hp : 0 < 1 / E.γ := one_div_pos.2 E.γ_pos
  set θ' := (E.θL + θbar) / 2 with hθ'
  have hθ'0 : 0 ≤ θ' := by rw [hθ']; linarith
  have hc : 0 < θbar ^ (1 / E.γ) - θ' ^ (1 / E.γ) := by
    have := Real.rpow_lt_rpow hθ'0 (show θ' < θbar by rw [hθ']; linarith) hp
    linarith
  set c := θbar ^ (1 / E.γ) - θ' ^ (1 / E.γ)
  -- the integral is at least `c F(θ')`
  have hI : (Iic θ').indicator (fun _ => c) ≤ᵐ[E.μ]
      fun θ => max 0 (θbar ^ (1 / E.γ) - θ ^ (1 / E.γ)) := by
    filter_upwards [E.ae_mem] with θ hθ
    by_cases hle : θ ≤ θ'
    · rw [indicator_of_mem (show θ ∈ Iic θ' from hle)]
      have := Real.rpow_le_rpow (hθL.le.trans hθ.1) hle hp.le
      exact le_max_of_le_right (by linarith)
    · rw [indicator_of_notMem (show θ ∉ Iic θ' from hle)]
      exact le_max_left _ _
  have hmono := integral_mono_ae ((integrable_const c).indicator measurableSet_Iic)
    (E.integrable_g (hθL.le.trans h.le)) hI
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul] at hmono
  have hμ : 0 < E.μ.real (Iic θ') :=
    ENNReal.toReal_pos (hF θ' (by rw [hθ']; linarith)).ne' (measure_ne_top _ _)
  have hint : 0 < ∫ θ, max 0 (θbar ^ (1 / E.γ) - θ ^ (1 / E.γ)) ∂E.μ :=
    lt_of_lt_of_le (mul_pos hμ hc) hmono
  exact mul_pos (Real.rpow_pos_of_pos (one_pos.trans_le (E.one_le_liq (hθL.trans h))) _) hint

/-! ## The theorem -/

/-- **Theorem 1 of the note (corrected Theorem 5 of HT).** -/
theorem bubble_necessity (hF : ∀ θ > E.θL, 0 < E.μ (Iic θ)) {G : ℝ} (hG : 0 < G)
    (hA : Tendsto (fun t => E.A (t + 1) / E.A t) atTop (𝓝 (G ^ E.γ)))
    (h1 : ((G ^ E.γ * E.θL / (E.β * E.meanθ) : ℝ) : EReal) < Gd E.D)
    (h2 : Gd E.D < G) :
    ∃ m > 0, ∃ T, ∀ P θbar, E.IsEquilibriumPath P θbar →
      (∀ t ≥ T, m * E.A t ^ (1 / E.γ) ≤ P t) ∧ E.IsAsymptoticallyBubbly P := by
  have hθL := E.θL_pos
  have hβ := E.β_pos
  have hγ := E.γ_pos
  have hp : 0 < 1 / E.γ := one_div_pos.2 hγ
  set ℛ0 := E.liq E.θL with hℛ0_def
  have hℛ0 : 1 ≤ ℛ0 := E.one_le_liq hθL
  have hGγ : 0 < G ^ E.γ := Real.rpow_pos_of_pos hG _
  -- the autarky interest rate is `G^γ / (β ℛ(θ_L))`
  have hL : G ^ E.γ * E.θL / (E.β * E.meanθ) = G ^ E.γ / (E.β * ℛ0) := by
    have hmean : E.meanθ = ℛ0 * E.θL := by
      rw [hℛ0_def, liq_θL]; field_simp
    rw [hmean]
    field_simp
  rw [hL] at h1
  -- `G^γ / (β ℛ(θ_L)) < R̄ < G_d < c < G`
  obtain ⟨Rbar, hLR, hRG⟩ := EReal.exists_between_coe_real h1
  obtain ⟨c, hGc, hcG⟩ := EReal.exists_between_coe_real h2
  have hLR' : G ^ E.γ / (E.β * ℛ0) < Rbar := EReal.coe_lt_coe_iff.1 hLR
  have hRbar0 : 0 < Rbar := lt_of_le_of_lt (by positivity) hLR'
  have hRc : Rbar < c := EReal.coe_lt_coe_iff.1 (hRG.trans hGc)
  have hcG' : c < G := EReal.coe_lt_coe_iff.1 hcG
  -- Step 1: `A_{t+1} ≤ R̄ β A_t ℛ(θ̄)` for `θ̄ ∈ [θ_L, θ_L + ν]` and large `t`
  have hgap : 0 < Rbar * E.β * ℛ0 - G ^ E.γ := by
    rw [div_lt_iff₀ (by positivity)] at hLR'
    linarith
  set gap := Rbar * E.β * ℛ0 - G ^ E.γ
  set κ := min (ℛ0 / 2) (gap / (2 * (Rbar * E.β + 1))) with hκ_def
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ gap / (2 * (Rbar * E.β + 1)) := min_le_right _ _
  have hκ2 : κ * (Rbar * E.β + 1) ≤ gap / 2 := by
    rw [le_div_iff₀ (by positivity)] at hκ1
    linarith
  obtain ⟨ν₀, hν₀, hν₀c⟩ := Metric.continuousWithinAt_iff.1
    (E.continuousOn_liq E.θL ⟨le_rfl, E.θL_lt_θH.le⟩) κ hκ0
  set ν := min (ν₀ / 2) ((E.θH - E.θL) / 2) with hν_def
  have hν0 : 0 < ν := by have := E.θL_lt_θH; positivity
  have hνν₀ : ν < ν₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hνθ : E.θL + ν < E.θH := by
    have : ν ≤ (E.θH - E.θL) / 2 := min_le_right _ _
    linarith [E.θL_lt_θH]
  have hliq : ∀ θb ∈ Icc E.θL (E.θL + ν), ℛ0 - κ < E.liq θb := by
    intro θb hθb
    have hd : dist θb E.θL < ν₀ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hθb.1])]
      linarith [hθb.2]
    have := hν₀c ⟨hθb.1, by linarith [hθb.2]⟩ hd
    rw [Real.dist_eq] at this
    linarith [neg_abs_le (E.liq θb - ℛ0)]
  -- Step 2: eventually `A_{t+1}/A_t < G^γ + κ` and `(A_{t+1}/A_t)^{1/γ} > c`
  have hA' : Tendsto (fun t => (E.A (t + 1) / E.A t) ^ (1 / E.γ)) atTop (𝓝 G) := by
    have := hA.rpow_const (p := 1 / E.γ) (Or.inr hp.le)
    have e : (G ^ E.γ) ^ (1 / E.γ) = G := by rw [one_div, Real.rpow_rpow_inv hG.le hγ.ne']
    rwa [e] at this
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hA.eventually (Iio_mem_nhds (show G ^ E.γ < G ^ E.γ + κ by linarith))).and
      (hA'.eventually (Ioi_mem_nhds hcG')))
  have hpow : ∀ t, (E.A (t + 1) / E.A t) ^ (1 / E.γ) = E.A (t + 1) ^ (1 / E.γ) / E.A t ^ (1 / E.γ) :=
    fun t => Real.div_rpow (E.A_pos _).le (E.A_pos _).le _
  have hrate : ∀ t ≥ T, ∀ θb ∈ Icc E.θL (E.θL + ν),
      E.A (t + 1) ≤ Rbar * E.β * E.A t * E.liq θb := by
    intro t ht θb hθb
    have hAt := E.A_pos t
    have h1 : E.A (t + 1) < (G ^ E.γ + κ) * E.A t := by
      have := (hT t ht).1
      rwa [div_lt_iff₀ hAt] at this
    have h2 := hliq θb hθb
    have h3 : G ^ E.γ + κ ≤ Rbar * E.β * (ℛ0 - κ) := by nlinarith
    have h4 : Rbar * E.β * (ℛ0 - κ) ≤ Rbar * E.β * E.liq θb :=
      mul_le_mul_of_nonneg_left h2.le (by positivity)
    nlinarith
  have hgrow : ∀ t ≥ T, c * E.A t ^ (1 / E.γ) < E.A (t + 1) ^ (1 / E.γ) := by
    intro t ht
    have := (hT t ht).2
    rwa [hpow, lt_div_iff₀ (Real.rpow_pos_of_pos (E.A_pos t) _)] at this
  -- Step 3: `m = min g` on `[θ_L + ν, θ_H]`
  obtain ⟨θm, hθm, hθmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hνθ.le)
    (E.continuousOn_g.mono (Icc_subset_Icc (by linarith) le_rfl))
  set m := E.g θm with hm_def
  have hm0 : 0 < m := E.g_pos hF (by linarith [hθm.1])
  -- Step 4: near autarky, `R_t ≤ R̄` and the economy stays near autarky
  have hPnn : ∀ P θbar, E.IsEquilibriumPath P θbar → ∀ t, 0 ≤ P t := by
    intro P θbar h t
    rw [(h t).2.1]
    exact mul_nonneg (Real.rpow_nonneg (E.A_pos t).le _) (E.g_nonneg _)
  have step : ∀ P θbar, E.IsEquilibriumPath P θbar → ∀ t ≥ T,
      P t < m * E.A t ^ (1 / E.γ) →
      P (t + 1) + E.D (t + 1) ≤ Rbar * P t ∧ P (t + 1) < m * E.A (t + 1) ^ (1 / E.γ) := by
    intro P θbar h t ht hPt
    obtain ⟨hθ, hPg, hEuler⟩ := h t
    have hAp := Real.rpow_pos_of_pos (E.A_pos t) (1 / E.γ)
    have hθν : θbar t ∈ Icc E.θL (E.θL + ν) := by
      refine ⟨hθ.1, ?_⟩
      by_contra hlt
      push Not at hlt
      have hgm : m ≤ E.g (θbar t) := hθmin ⟨hlt.le, hθ.2⟩
      rw [hPg] at hPt
      have := mul_le_mul_of_nonneg_left hgm hAp.le
      linarith
    have hr := hrate t ht _ hθν
    have hP0 := hPnn P θbar h t
    have hpos : 0 < E.β * E.A t * E.liq (θbar t) :=
      mul_pos (mul_pos hβ (E.A_pos t)) (one_pos.trans_le (E.one_le_liq (hθL.trans_le hθ.1)))
    have hc : P (t + 1) + E.D (t + 1) ≤ Rbar * P t := by
      have h5 : E.β * E.A t * E.liq (θbar t) * (P (t + 1) + E.D (t + 1)) ≤
          E.β * E.A t * E.liq (θbar t) * (Rbar * P t) := by
        rw [← hEuler]
        nlinarith
      exact le_of_mul_le_mul_left h5 hpos
    refine ⟨hc, ?_⟩
    have := E.D_nonneg (t + 1)
    have h6 := mul_lt_mul_of_pos_left hPt hRbar0
    have h7 : Rbar * E.A t ^ (1 / E.γ) < E.A (t + 1) ^ (1 / E.γ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hRc.le hAp.le) (hgrow t ht)
    have h8 := mul_lt_mul_of_pos_left h7 hm0
    nlinarith
  -- Step 5: the trap lemma gives the lower bound
  have hlower : ∀ P θbar, E.IsEquilibriumPath P θbar → ∀ t ≥ T,
      m * E.A t ^ (1 / E.γ) ≤ P t := by
    intro P θbar h t₀ ht₀
    by_contra hlt
    push Not at hlt
    have trapped : ∀ n, P (t₀ + n) < m * E.A (t₀ + n) ^ (1 / E.γ) := by
      intro n
      induction n with
      | zero => simpa using hlt
      | succ n ih => exact (step P θbar h (t₀ + n) (by omega) ih).2
    have hbound : ∀ t ≥ t₀, P (t + 1) + E.D (t + 1) ≤ Rbar * P t := by
      intro t ht
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact (step P θbar h (t₀ + n) (by omega) (trapped n)).1
    have := autarky_trap hRbar0 (hPnn P θbar h) E.D_nonneg hbound
    exact (not_lt.2 this) hRG
  refine ⟨m, hm0, T, fun P θbar h => ⟨hlower P θbar h, ?_⟩⟩
  -- Step 6: prices are positive, and `∑ D_t / P_t < ∞`
  have hpos : ∀ t, 0 < P t := by
    intro t
    by_contra h0
    push Not at h0
    have hz : P t = 0 := le_antisymm h0 (hPnn P θbar h t)
    have hzero : ∀ n, P (t + n) = 0 := by
      intro n
      induction n with
      | zero => simpa using hz
      | succ n ih =>
        obtain ⟨hθ, -, hEuler⟩ := h (t + n)
        rw [ih, mul_zero] at hEuler
        have hq : 0 < E.β * E.A (t + n) * E.liq (θbar (t + n)) :=
          mul_pos (mul_pos hβ (E.A_pos _)) (one_pos.trans_le (E.one_le_liq (hθL.trans_le hθ.1)))
        have h0' : P (t + n + 1) + E.D (t + n + 1) = 0 := by
          rcases mul_eq_zero.1 hEuler.symm with h' | h'
          · exact absurd h' hq.ne'
          · exact h'
        have := hPnn P θbar h (t + n + 1)
        have := E.D_nonneg (t + n + 1)
        rw [← add_assoc]
        linarith
    have h1 := hlower P θbar h (t + T) (by omega)
    rw [hzero] at h1
    have := mul_pos hm0 (Real.rpow_pos_of_pos (E.A_pos (t + T)) (1 / E.γ))
    linarith
  have hsum : Summable fun t => E.D t / E.A t ^ (1 / E.γ) :=
    summable_div_of_Gd_lt E.D_nonneg (fun t => Real.rpow_pos_of_pos (E.A_pos t) _) hGc
      (eventually_atTop.2 ⟨T, fun t ht => by
        rw [← hpow]; exact le_of_lt (hT t ht).2⟩)
  refine ⟨isBubbly_of_summable E.D_nonneg hpos ?_, m, hm0,
    eventually_atTop.2 ⟨T, hlower P θbar h⟩⟩
  rw [← summable_nat_add_iff T]
  refine (((summable_nat_add_iff T).2 hsum).div_const m).of_nonneg_of_le
    (fun n => div_nonneg (E.D_nonneg _) (hpos _).le) fun n => ?_
  have ha := Real.rpow_pos_of_pos (E.A_pos (n + T)) (1 / E.γ)
  have hpn := hpos (n + T)
  have hl := hlower P θbar h (n + T) (by omega)
  rw [div_div, div_le_div_iff₀ hpn (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) (E.D_nonneg _)

end BewleyEconomy

end BubbleNecessity
