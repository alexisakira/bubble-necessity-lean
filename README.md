# Lean proofs for "Bubble Necessity Theorem"

[![Lean](https://github.com/alexisakira/bubble-necessity-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/alexisakira/bubble-necessity-lean/actions/workflows/lean.yml)

Machine-checked proofs, in [Lean 4](https://lean-lang.org/) and
[Mathlib](https://github.com/leanprover-community/mathlib4), of the results in

* Tomohiro Hirano and Alexis Akira Toda, "[Bubble Necessity Theorem](https://doi.org/10.1086/732528)",
  *Journal of Political Economy* (2025) ("HT").
* Tomohiro Hirano and Alexis Akira Toda, "[Bubble Necessity Theorem: Corrigendum and Simplified
  Proof](https://alexisakira.github.io/files/note_necessity.pdf)" ("the note").

All results of HT and the note are formalized, except Theorem 3 of HT (see below). Where the note
corrects HT, the corrected version is formalized: Theorem 5 of HT, which is false (Proposition 3.2 of
the note gives a counterexample), is replaced by Theorem 1 of the note. Proposition 4 of HT is
formalized in a lighter version.

`PaperResults.lean` lists every formalized result, in paper order, with the Lean
theorems that prove it, and checks that none uses `sorry` (a missing proof) or an axiom beyond
the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`). CI runs this
check on every push. `ROADMAP.md` lists the status of every result and the modeling choices.

## What Lean checks, and what it does not

Lean checks that each proof is correct, given the Lean statement. It cannot check that the
Lean statement says the same thing as the paper. To make this comparison easy, every
assumption is spelled out in the Lean files, with comments that follow the paper's notation.

## Folder structure

| Path | Content |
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
| `LICENSE` | Apache License 2.0 |
| `PaperResults.lean` | Lists each result, in paper order, with the Lean theorems that prove it, and checks their axioms |
| `.github/workflows/lean.yml` | CI: builds the project and runs `PaperResults.lean` on every push |
| `CITATION.cff` | How to cite (GitHub's "Cite this repository" button) |
| `LICENSE` | Apache License 2.0 |

## How to build

Build outside any synced folder (Dropbox, OneDrive): the build folder `.lake` grows to
several GB, mostly the precompiled Mathlib.

**Windows (PowerShell).**

```
# 1. Git (skip if `git --version` works)
winget install --id Git.Git -e

# 2. Lean version manager elan (skip if `elan --version` works); open a new PowerShell window afterwards
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1

# 3. Clone, download compiled Mathlib, then build everything
cd C:\lean
git clone https://github.com/alexisakira/bubble-necessity-lean bubble_necessity
cd C:\lean\bubble_necessity
lake exe cache get
lake build

# 4. Check every result, in paper order
lake env lean PaperResults.lean
```

**macOS and Linux.**

```
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
# then, in a new terminal:
git clone https://github.com/alexisakira/bubble-necessity-lean
cd bubble-necessity-lean
lake exe cache get
lake build
lake env lean PaperResults.lean
```

elan reads the file `lean-toolchain` and installs the right Lean version (v4.35.0) itself.
Without `lake exe cache get`, `lake build` compiles all of Mathlib, which takes hours.

The last command prints one line per result, for example

```
OK  HT Proposition 2: TwoSectorEconomy.proposition_2
```

A missing proof or a nonstandard axiom gives an error instead.

## Dependencies

* Mathlib (tag v4.35.0).

## Not formalized here

Theorem 3 of HT (Diamond model) is not formalized here: it is superseded by Pham and Toda, whose
Lean proofs are at https://github.com/alexisakira/tirole-lean.

## Citation

If you use these proofs, please cite the paper. GitHub's "Cite this repository" button
(from `CITATION.cff`) gives the reference in BibTeX and APA.

## License

Apache License 2.0; see [LICENSE](LICENSE). Copyright 2026 Alexis Akira Toda.
