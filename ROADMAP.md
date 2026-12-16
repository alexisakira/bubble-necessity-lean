# Roadmap

Lean 4 (v4.35.0) + Mathlib (v4.35.0). "Done" means proved with no `sorry`, and
`PaperResults.lean` shows only the standard axioms.

## Status

| Result | Lean | Status |
|---|---|---|
| HT Lemma 1 (bubble characterization) | `fundValue_lt_iff_summable`, `isBubbleless_iff_not_summable` | Done (from the tirole project) |
| Note Lemma 2.1 (autarky trap) | `autarky_trap_bound`, `autarky_trap` | Done |
| `G_d` lemmas | `lt_Gd_iff`, `Gd_le_of_le_pow`, `exists_le_pow_of_Gd_lt`, `isBubbly_of_summable` | Done |
| Note Lemma 5.1 | `OLGEconomy.low_rate` | Done |
| Note Theorem 2 (OLG necessity) | `OLGEconomy.bubble_necessity` | Done (uses `G_t` where the note has `G_{t+1}`, see `autarkyRate`) |
| HT Theorem 2 | `OLGEconomy.HT_theorem_2`, `HTAssumption.toAssumption` | Done (derived from Theorem 2 of the note) |
| Note Theorem 1 (corrected Theorem 5 of HT) | `BewleyEconomy.bubble_necessity` | Done |
| Note Proposition 3.2 (counterexample) | `counterexample`, `HT_theorem_5_false`, `cex_autarkyRate` | Done (existence by a monotone backward iteration instead of nested compact sets); agents optimize along the path (`cex_optimal`, via Lemma 3.1) |
| Note Lemma 3.1 (sufficiency in the Bewley model) | `Bewley/Optimality.lean` | Done (`lemma_3_1` in `Bewley/Optimality.lean`: i.i.d. shocks on a general probability space; proof by a pointwise tangent bound plus independence, no concavity of `V_t` needed) |
| HT Proposition 4 (Bewley equilibrium system) | `Bewley/Proposition4.lean` | Lighter version done: given (34a), market clearing ⇔ (36) (`proposition_4_clearing`); if the threshold plan is optimal, (34a) holds (`proposition_4_foc`, by a one-period deviation and continuity of ℛ). Not formalized: common wealth across agents and the derivation of the threshold rule |
| HT Lemmas A6, A7 (wealth bounds) | `InvestmentEconomy.wealth_ge`, `InvestmentEconomy.wealth0_ge` | Done |
| Perron–Frobenius (Horn–Johnson 8.3.1, 8.4.4), as used in Lemma A7 | `exists_pos_left_eigenvector`, `norm_le_of_pos_left_eigenvector`, `specRad_eq_of_pos_left_eigenvector` | Done (not in Mathlib; Collatz–Wielandt proof) |
| HT Theorem 4 (Bewley model with investment shocks) | `InvestmentEconomy.HT_theorem_4` | Done (equilibrium in reduced form: wealth law (A17) and `P_t ≥ β W_{0t}`) |
| HT Theorem 3 (Diamond model) | none | Not formalized: superseded by Pham and Toda; see https://github.com/alexisakira/tirole-lean |
| HT Proposition 1 (textbook economy) | `TextbookEconomy.proposition_1` | Done (with `isLogOptimal_one_iff`: the young save `β w`) |
| HT Proposition 2 (two sectors with land) | `TwoSectorEconomy.proposition_2` | Done (firms maximize profits; existence, `w_t = G_1^t`, `P_t = β G_1^t`, bubble) |
| HT Proposition 3 (CES, stock market bubble) | `CESEconomy.proposition_3` | Done for `σ ≠ 1` (where the CES formula is defined); `r_t, w_t` are the partial derivatives of `F` |
| Note Lemma 4.1 (optimality of the young) | `isOptimal_one_iff` (with `QuasiconcaveOn.hasFDerivAt_nonneg`) | Done (differentiability of `U_t` suffices; HT assumes C¹) |
| HT Theorem 1 (existence), with the note's repairs | `UtilityOLG.exists_equilibrium`, `UtilityOLG.foc_of_isEquilibrium` | Done (needs `D_t > 0` infinitely often, as in the note) |
| Note Theorem 2 for economies with utility functions | `UtilityOLG.bubble_necessity`, `UtilityOLG.isPricePath_of_isEquilibrium` | Done (equilibria with `P_t ≥ 0` satisfy (14) of HT with `f_t = 1/M_t(a_t ·, a_t ·)`) |

## Modeling choices to confirm

1. **Growth rates in `EReal`.** `G_d = limsup D_t^{1/t}`, `G̲ = liminf G_t`, the autarky
   rate `R = limsup f_t(1, G_{t+1} w_{t+1})`, and `G = liminf A_t^{1/(γt)}` are `EReal`-valued
   (the real `limsup` is a junk value for unbounded sequences). The conditions `R < G_d < G`
   are stated literally.
2. **OLG in reduced form.** The forward rate functions `f_t = 1/M_t(a_t ·, a_t ·)` are the
   primitive, with `f_t ≥ 0`. Equilibrium prices are sequences with `0 ≤ P_t ≤ a_t` and,
   when `P_t < a_t`, `f_t(1 - p_t, z_t) P_t = P_{t+1} + D_{t+1}` (eq. (14) of HT). The case
   `P_t = a_t` of (14) is not imposed, which makes the necessity theorem slightly stronger.
   `OLG/Existence.lean` links this to utility functions: equilibria with nonnegative prices
   satisfy (14), so the necessity theorem applies to them (`UtilityOLG.bubble_necessity`).
3. **Uniformity.** The necessity theorems give `ε` (or `m`) and `T` before the equilibrium,
   as in the note: `∃ ε T, ∀ P, equilibrium → ∀ t ≥ T, P_t ≥ ε a_t`.
4. **Bubbly** (Definition 1 of HT) is stated for positive prices, with the gross return
   `R_{t+1} = (P_{t+1} + D_{t+1}) / P_t` in place of Arrow–Debreu prices. The theorems prove
   positivity.
5. **Bewley model.** The shock distribution `F` is a probability measure on `ℝ` with
   `μ([θ_L, θ_H]ᶜ) = 0`. An equilibrium path is a pair `(P_t, θ̄_t)` with
   `θ̄_t ∈ [θ_L, θ_H]`, (36) of HT, and (34a) of HT in the form
   `A_{t+1} P_t = β A_t ℛ(θ̄_t)(P_{t+1} + D_{t+1})`. Lemma 3.1 of the note (`Bewley/Optimality.lean`)
   shows that such a path, with its candidate plan, is optimal for agents; the converse
   (Proposition 4 of HT) is formalized in a lighter version (`Bewley/Proposition4.lean`).
