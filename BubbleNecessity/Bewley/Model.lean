import BubbleNecessity.AutarkyTrap

/-!
# Bewley model with preference shocks

HT §V.C and note §3. Agents have quasi-linear utility `E₀ ∑ β^t (θ_t u(c_t) - ℓ_t)` with CRRA
`u` (relative risk aversion `γ`), i.i.d. preference shocks `θ ~ F` on `[θ_L, θ_H]`, labor
productivity `A_t`, and an asset paying `D_t`.

Equilibrium is described by Proposition 4 of HT: thresholds `θ̄_t ∈ [θ_L, θ_H]` with
* (34a) `1 / A_t = (β R_t / A_{t+1}) ℛ(θ̄_t)`, where `R_t = (P_{t+1} + D_{t+1}) / P_t` and
  `ℛ(θ̄) = ∫ max{1, θ / θ̄} dF(θ)` is the liquidity premium (35);
* (36) `P_t = A_t^{1/γ} g(θ̄_t)` with
  `g(θ̄) = ℛ(θ̄)^{1/γ} ∫ max{0, θ̄^{1/γ} - θ^{1/γ}} dF(θ)`.

Here these conditions *define* an equilibrium path (`IsEquilibriumPath`). That the paths are
equilibria of the economy with optimizing agents is Proposition 4 of HT (necessity) and
Lemma 3.1 of the note (sufficiency); both are to do (`Bewley/Optimality.lean`).
-/

open Set Filter Topology MeasureTheory

namespace BubbleNecessity

/-- A Bewley economy with preference shocks. -/
structure BewleyEconomy where
  /-- discount factor -/
  β : ℝ
  /-- relative risk aversion -/
  γ : ℝ
  θL : ℝ
  θH : ℝ
  /-- distribution `F` of the preference shock -/
  μ : Measure ℝ
  /-- labor productivity -/
  A : ℕ → ℝ
  /-- dividend -/
  D : ℕ → ℝ
  β_pos : 0 < β
  β_lt_one : β < 1
  γ_pos : 0 < γ
  θL_pos : 0 < θL
  θL_lt_θH : θL < θH
  isProb : IsProbabilityMeasure μ
  /-- `F` is supported on `[θ_L, θ_H]` -/
  support : μ (Icc θL θH)ᶜ = 0
  A_pos : ∀ t, 0 < A t
  D_nonneg : ∀ t, 0 ≤ D t

namespace BewleyEconomy

instance (E : BewleyEconomy) : IsProbabilityMeasure E.μ := E.isProb

variable (E : BewleyEconomy)

/-- Almost every shock lies in `[θ_L, θ_H]`. -/
lemma ae_mem : ∀ᵐ θ ∂E.μ, θ ∈ Icc E.θL E.θH := ae_iff.2 E.support

/-- The liquidity premium `ℛ(θ̄) = ∫ max{1, θ / θ̄} dF(θ)`, eq. (35) of HT. -/
noncomputable def liq (θbar : ℝ) : ℝ := ∫ θ, max 1 (θ / θbar) ∂E.μ

/-- `g(θ̄) = ℛ(θ̄)^{1/γ} ∫ max{0, θ̄^{1/γ} - θ^{1/γ}} dF(θ)`, so that `P_t = A_t^{1/γ} g(θ̄_t)`
by eq. (36) of HT. -/
noncomputable def g (θbar : ℝ) : ℝ :=
  E.liq θbar ^ (1 / E.γ) * ∫ θ, max 0 (θbar ^ (1 / E.γ) - θ ^ (1 / E.γ)) ∂E.μ

/-- The mean `E[θ]`. -/
noncomputable def meanθ : ℝ := ∫ θ, θ ∂E.μ

/-- Equilibrium paths, as characterized by Proposition 4 of HT: (34a) and (36). Eq. (34a) is
written as `A_{t+1} P_t = β A_t ℛ(θ̄_t) (P_{t+1} + D_{t+1})`, which avoids dividing by `P_t`. -/
def IsEquilibriumPath (P θbar : ℕ → ℝ) : Prop :=
  ∀ t, θbar t ∈ Icc E.θL E.θH ∧ P t = E.A t ^ (1 / E.γ) * E.g (θbar t) ∧
    E.A (t + 1) * P t = E.β * E.A t * E.liq (θbar t) * (P (t + 1) + E.D (t + 1))

/-- Asymptotically bubbly in the Bewley model: bubbly and `liminf P_t / A_t^{1/γ} > 0`. -/
def IsAsymptoticallyBubbly (P : ℕ → ℝ) : Prop :=
  BubbleNecessity.IsAsymptoticallyBubbly (fun t => E.A t ^ (1 / E.γ)) E.D P

/-- Assumption 6 of HT: `θ_L` is an isolated point mass, `0 < F(θ_L) = F(θ_L + δ) < 1`. -/
def HTAssumption6 (δ : ℝ) : Prop :=
  0 < δ ∧ 0 < E.μ (Iic E.θL) ∧ E.μ (Iic E.θL) = E.μ (Iic (E.θL + δ)) ∧
    E.μ (Iic (E.θL + δ)) < 1

/-- `G = liminf_t A_t^{1/(γ t)}`, eq. (37) of HT. -/
noncomputable def lowerGrowth : EReal :=
  liminf (fun t : ℕ => ((E.A t ^ (1 / (E.γ * t)) : ℝ) : EReal)) atTop

end BewleyEconomy

end BubbleNecessity
