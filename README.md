# Lean proofs for "Bubble Necessity Theorem"

Machine-checked proofs (Lean 4 + Mathlib) of the results in

* Hirano and Toda (2025), "[Bubble Necessity Theorem](https://doi.org/10.1086/732528)", *Journal of Political Economy* ("HT").
* Hirano and Toda, "[Bubble Necessity Theorem: Corrigendum and Simplified Proof](https://alexisakira.github.io/files/note_necessity.pdf)" ("the note").

## Folder structure

| File | Content |
|---|---|
| `BubbleNecessity/Common/Bubble.lean` | No-arbitrage, fundamental value, bubbleless prices |
| `BubbleNecessity/Common/BubbleCharacterization.lean` | Lemma 1 of HT (Montrucchio): with `P_t > 0`, a bubble iff `∑ D_t/P_t < ∞` |
| `BubbleNecessity/Common/GrowthRate.lean` | `G_d = limsup D_t^{1/t}`; bubbly, fundamental, asymptotically bubbly (Definitions 1, 2 of HT) |
| `BubbleNecessity/Examples/LogUtility.lean` | The young with Cobb–Douglas utility save `β w` |
| `BubbleNecessity/Examples/Textbook.lean` | Proposition 1 of HT |
| `BubbleNecessity/Examples/TwoSector.lean` | Proposition 2 of HT |
| `BubbleNecessity/Examples/CES.lean` | Proposition 3 of HT |
| `BubbleNecessity/AutarkyTrap.lean` | Lemma 2.1 of the note (autarky trap) |
| `BubbleNecessity/OLG/Model.lean` | OLG model in reduced form: forward rates `f_t`, pricing equation (14) of HT, Assumption 2 of the note |
| `BubbleNecessity/OLG/Necessity.lean` | Lemma 5.1 and Theorem 2 of the note; Theorem 2 of HT |
| `BubbleNecessity/OLG/Utility.lean` | Utility functions (Assumption 1 of HT and of the note); Lemma 4.1 of the note (optimality of the young) |
| `BubbleNecessity/OLG/Existence.lean` | Theorem 1 of HT (existence of equilibrium) with the repairs of §4 of the note; necessity theorem for economies with utility functions |
| `BubbleNecessity/Bewley/Model.lean` | Bewley model with preference shocks: `ℛ`, `g`, equilibrium paths (Proposition 4 of HT) |
| `BubbleNecessity/Bewley/Necessity.lean` | Theorem 1 of the note (corrected Theorem 5 of HT) |
| `BubbleNecessity/Bewley/Counterexample.lean` | Proposition 3.2 of the note; Theorem 5 of HT is false |
| `BubbleNecessity/Bewley/Optimality.lean` | Lemma 3.1 of the note: the conditions of Proposition 4 of HT are sufficient for optimality |
| `BubbleNecessity/Bewley/CounterexampleOptimality.lean` | Agents optimize along the counterexample path; a canonical i.i.d. shock space |
| `BubbleNecessity/Bewley/Proposition4.lean` | Proposition 4 of HT, lighter version: market clearing ⇔ (36); optimality of the threshold plan ⇒ (34a) |
| `BubbleNecessity/Common/PerronFrobenius.lean` | Spectral radius; the part of the Perron–Frobenius theorem used by HT (not in Mathlib) |
| `BubbleNecessity/Investment/Necessity.lean` | Bewley model with investment shocks: Lemmas A6, A7 and Theorem 4 of HT |
| `ROADMAP.md` | Status of every result, and modeling choices |
| `PaperResults.lean` | Lists each result with the Lean theorems that prove it, and checks their axioms |
| `.github/workflows/lean.yml` | CI: builds the project and runs `PaperResults.lean` on every push |

## How to build (Windows)

Clone the repository (https://github.com/alexisakira/bubble-necessity-lean) into a folder outside Dropbox, for example `C:\lean\bubble_necessity`: the build folder
`.lake\` is several GB. In PowerShell:

```
# 1. Lean version manager elan (skip if `elan --version` works)
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1

# 2. Download compiled Mathlib, then build everything
cd C:\lean\bubble_necessity
lake exe cache get
lake build

# 3. Check every result, in paper order
lake env lean PaperResults.lean
```

## Dependencies

* Mathlib (tag v4.35.0).

## Not formalized here

Theorem 3 of HT (Diamond model) is not formalized here: it is superseded by Pham and Toda, whose
Lean proofs are at https://github.com/alexisakira/tirole-lean.
