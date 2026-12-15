import BubbleNecessity.Bewley.Model

/-!
# Counterexample to Theorem 5 of HT

Note, Proposition 3.2 (`prop:counterexample`). Let `γ = 1`, `β = 9/10`, `θ ∈ {1, 2}` with
probability `1/2` each, `A_t = 10 · 2^t`, and `D_t = 1`. All assumptions of Theorem 5 of HT
hold, with `G_d = 1`, `G = 2`, and `δ = 1/2` in Assumption 6. Yet there is an equilibrium with
`P_t ≤ 27/13` for all `t`, which is fundamental and asymptotically irrelevant.

Main results:
* `cex`: the economy.
* `counterexample`: Proposition 3.2 of the note, for equilibrium paths in the sense of
  Proposition 4 of HT. (That these paths are equilibria with optimizing agents is Lemma 3.1 of
  the note, to do.)
* `HT_theorem_5_false`: Theorem 5 of HT, as stated, is false.
* `cex_autarkyRate`: the autarky interest rate of the example is `40/27 > G_d = 1`.
-/

open Set Filter Topology MeasureTheory

namespace BubbleNecessity

/-- The economy of Proposition 3.2 of the note. -/
noncomputable def cex : BewleyEconomy where
  β := 9 / 10
  γ := 1
  θL := 1
  θH := 2
  μ := (1 / 2 : ENNReal) • Measure.dirac 1 + (1 / 2 : ENNReal) • Measure.dirac 2
  A t := 10 * 2 ^ t
  D _ := 1
  β_pos := by norm_num
  β_lt_one := by norm_num
  γ_pos := by norm_num
  θL_pos := by norm_num
  θL_lt_θH := by norm_num
  isProb := sorry
  support := sorry
  A_pos t := by positivity
  D_nonneg _ := by norm_num

/-- **Proposition 3.2 of the note.** The example satisfies Assumption 6 of HT with `δ = 1/2`
and (37) of HT with `G_d = 1`, `G = 2`, yet it has a fundamental, asymptotically irrelevant
equilibrium with `P_t ≤ 27/13`. -/
theorem counterexample :
    cex.HTAssumption6 (1 / 2) ∧ Gd cex.D = 1 ∧ cex.lowerGrowth = 2 ∧
      ∃ P θbar, cex.IsEquilibriumPath P θbar ∧ (∀ t, P t ≤ 27 / 13) ∧
        IsFundamental cex.D P ∧ Tendsto (fun t => P t / cex.A t) atTop (𝓝 0) := by
  sorry

/-- **Theorem 5 of HT is false**: Assumption 6 and `0 < G_d < G` do not imply that all
equilibria are asymptotically bubbly. -/
theorem HT_theorem_5_false :
    ¬ ∀ E : BewleyEconomy, (∃ δ, E.HTAssumption6 δ) → 0 < Gd E.D → Gd E.D < E.lowerGrowth →
      ∀ P θbar, E.IsEquilibriumPath P θbar → E.IsAsymptoticallyBubbly P := by
  sorry

/-- In the example, the autarky interest rate `G^γ θ_L / (β E[θ])` of Theorem 1 of the note
is `40/27 > G_d = 1`. -/
theorem cex_autarkyRate : (2 : ℝ) ^ cex.γ * cex.θL / (cex.β * cex.meanθ) = 40 / 27 := by
  sorry

end BubbleNecessity
