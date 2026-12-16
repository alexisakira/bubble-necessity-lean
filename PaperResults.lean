/-
# Check of all formalized results, in the order of the papers

Run from this folder (after `lake build`):

    lake env lean PaperResults.lean

Each line `#paper "label" name₁ name₂ …` names a result (by its LaTeX label in
note_necessity.tex, or by its number in Hirano and Toda (2025, JPE), "HT") and the Lean
theorems that prove it. For each line, Lean checks that every theorem is fully proved and
uses only the three standard axioms of Mathlib (`propext`, `Classical.choice`, `Quot.sound`).
A `sorry` or any other axiom gives an error.
-/
import BubbleNecessity

open Lean Elab Command BubbleNecessity

/-- Standard axioms used by Mathlib. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#paper "label" n₁ n₂ …`: check that the theorems `nᵢ` use only standard axioms. -/
elab "#paper " label:str names:ident* : command => do
  let mut shown : Array String := #[]
  for n in names do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
    let axs ← liftCoreM <| collectAxioms name
    let bad := axs.filter (fun a => a ∉ standardAxioms)
    unless bad.isEmpty do
      throwErrorAt n m!"{label.getString}: {name} depends on {bad.toList}"
    shown := shown.push (toString n.getId)
  logInfo m!"OK  {label.getString}: {", ".intercalate shown.toList}"

/-! HT, Section II -/
#paper "HT Lemma 1" fundValue_lt_iff_summable isBubbleless_iff_not_summable

/-! HT, Section 3 (examples) -/
#paper "HT Proposition 1" TextbookEconomy.proposition_1 isLogOptimal_one_iff isBubbly_iff_summable
#paper "HT Proposition 2" TwoSectorEconomy.proposition_2
#paper "HT Proposition 3" CESEconomy.proposition_3

/-! Note, Section 2 -/
#paper "lem:trap" autarky_trap_bound autarky_trap

/-! Note, Section 3 -/
#paper "Note Lemma 3.1 (sufficiency)" BewleyEconomy.lemma_3_1
#paper "Note Proposition 3.2: agents optimize" cex_optimal cex_lemma_3_1_hyps BewleyEconomy.shocks_infinitePi
#paper "HT Proposition 4 (lighter version)" BewleyEconomy.proposition_4_clearing BewleyEconomy.proposition_4_foc BewleyEconomy.isOptimal_of_lemma_3_1
#paper "prop:counterexample" counterexample HT_theorem_5_false cex_autarkyRate
#paper "thm:bewley2" BewleyEconomy.bubble_necessity

/-! Note, Section 4 -/
#paper "lem:A1" isOptimal_one_iff QuasiconcaveOn.hasFDerivAt_nonneg
#paper "HT Theorem 1 (existence)" UtilityOLG.exists_equilibrium UtilityOLG.foc_of_isEquilibrium

/-! Note, Section 5 -/
#paper "lem:lowrate" OLGEconomy.low_rate
#paper "thm:OLG" OLGEconomy.bubble_necessity
#paper "HT Theorem 2" OLGEconomy.HT_theorem_2 OLGEconomy.HTAssumption.toAssumption
#paper "thm:OLG, utility form" UtilityOLG.bubble_necessity UtilityOLG.isPricePath_of_isEquilibrium

/-! HT, Section 4.2 (Bewley model with investment shocks) -/
#paper "HT Lemmas A6, A7" InvestmentEconomy.wealth_ge InvestmentEconomy.wealth0_ge
#paper "Perron–Frobenius (HJ 8.3.1, 8.4.4)" exists_pos_left_eigenvector norm_le_of_pos_left_eigenvector specRad_eq_of_pos_left_eigenvector
#paper "HT Theorem 4" InvestmentEconomy.HT_theorem_4 InvestmentEconomy.bubble_necessity
