import BubbleNecessity.Bewley.Model

/-!
# Bubble necessity in the Bewley model with preference shocks (corrected Theorem 5 of HT)

Note, Theorem 1 (`thm:bewley2`). Suppose `F(θ) > 0` for all `θ > θ_L` and
`A_{t+1} / A_t → G^γ` with `G > 0`. If `G^γ θ_L / (β E[θ]) < G_d < G`, there are `m > 0` and
`T` such that every equilibrium satisfies `P_t ≥ m A_t^{1/γ}` for `t ≥ T`. In particular, all
equilibria are asymptotically bubbly.

Main results:
* `BewleyEconomy.continuousOn_liq`, `BewleyEconomy.continuousOn_g`, `BewleyEconomy.g_pos`:
  properties of `ℛ` and `g` used in the proof.
* `BewleyEconomy.bubble_necessity`: the theorem.
-/

open Set Filter Topology MeasureTheory

namespace BubbleNecessity

namespace BewleyEconomy

variable (E : BewleyEconomy)

/-- `ℛ(θ_L) = E[θ] / θ_L`. -/
lemma liq_θL : E.liq E.θL = E.meanθ / E.θL := by
  sorry

/-- `ℛ` is continuous on `[θ_L, θ_H]` (dominated convergence). -/
lemma continuousOn_liq : ContinuousOn E.liq (Icc E.θL E.θH) := by
  sorry

/-- `g` is continuous on `[θ_L, θ_H]` (dominated convergence). -/
lemma continuousOn_g : ContinuousOn E.g (Icc E.θL E.θH) := by
  sorry

/-- If `F(θ) > 0` for all `θ > θ_L`, then `g(θ̄) > 0` for `θ̄ > θ_L`. -/
lemma g_pos (hF : ∀ θ > E.θL, 0 < E.μ (Iic θ)) {θbar : ℝ} (h : E.θL < θbar) : 0 < E.g θbar := by
  sorry

/-- **Theorem 1 of the note (corrected Theorem 5 of HT).** -/
theorem bubble_necessity (hF : ∀ θ > E.θL, 0 < E.μ (Iic θ)) {G : ℝ} (hG : 0 < G)
    (hA : Tendsto (fun t => E.A (t + 1) / E.A t) atTop (𝓝 (G ^ E.γ)))
    (h1 : ((G ^ E.γ * E.θL / (E.β * E.meanθ) : ℝ) : EReal) < Gd E.D)
    (h2 : Gd E.D < G) :
    ∃ m > 0, ∃ T, ∀ P θbar, E.IsEquilibriumPath P θbar →
      (∀ t ≥ T, m * E.A t ^ (1 / E.γ) ≤ P t) ∧ E.IsAsymptoticallyBubbly P := by
  sorry

end BewleyEconomy

end BubbleNecessity
