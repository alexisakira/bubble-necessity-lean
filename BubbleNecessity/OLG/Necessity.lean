import BubbleNecessity.OLG.Model

/-!
# Bubble necessity in the OLG model

Note, §5: Lemma 5.1 (`lem:lowrate`) and Theorem 2 (`thm:OLG`), and Theorem 2 of HT as a
special case.

Main results:
* `OLGEconomy.low_rate`: near autarky, the interest rate is at most the autarky rate plus `η`.
* `OLGEconomy.bubble_necessity`: if `R < G_d < G̲`, there are `ε > 0` and `T` such that every
  equilibrium has `P_t / a_t ≥ ε` for `t ≥ T`, and every equilibrium is bubbly.
* `OLGEconomy.HT_theorem_2`: Theorem 2 of HT (Assumptions 2 and 3 of HT, `f(1, Gw) < G_d < G`).
-/

open Set Filter Topology

namespace BubbleNecessity

namespace OLGEconomy

variable (E : OLGEconomy)

/-- **Lemma 5.1 of the note.** For every `η > 0` there are `ε ∈ (0, 1/2)` and `T` such that in
every equilibrium, `t ≥ T` and `P_t / a_t < ε` imply `R_t ≤ f_t(1, G_{t+1} w_{t+1}) + η`. -/
theorem low_rate (hA : E.Assumption) (hG : Gd E.D < E.lowerGrowth) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ε < 1 / 2 ∧ ∃ T, ∀ P, E.IsPricePath P → ∀ t ≥ T, P t < ε * E.a t →
      P (t + 1) + E.D (t + 1) ≤ (E.f t (1, E.G (t + 1) * E.w (t + 1)) + η) * P t := by
  sorry

/-- **Theorem 2 of the note (bubble necessity in OLG models).** Under Assumption 2 of the
note, if `R < G_d < G̲`, there are `ε > 0` and `T` such that every equilibrium satisfies
`P_t ≥ ε a_t` for all `t ≥ T`. In particular, all equilibria are asymptotically bubbly. -/
theorem bubble_necessity (hA : E.Assumption) (hR : E.autarkyRate < Gd E.D)
    (hG : Gd E.D < E.lowerGrowth) :
    ∃ ε > 0, ∃ T, ∀ P, E.IsPricePath P →
      (∀ t ≥ T, ε * E.a t ≤ P t) ∧ IsAsymptoticallyBubbly E.a E.D P := by
  sorry

/-- Assumptions 2 and 3 of HT: `G_t → G > 0`, `w_t → w ≥ 0`, each `f_t` is continuous, and
`f_t → f` uniformly on compact subsets of `ℝ₊₊ × ℝ₊`, with `f` continuous. -/
structure HTAssumption (G w : ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  G_pos : 0 < G
  w_nonneg : 0 ≤ w
  tendsto_G : Tendsto E.G atTop (𝓝 G)
  tendsto_w : Tendsto E.w atTop (𝓝 w)
  f_cont_t : ∀ t, ContinuousOn (E.f t) dom
  f_cont : ContinuousOn f dom
  f_unif : ∀ K ⊆ dom, IsCompact K → TendstoUniformlyOn E.f f atTop K

/-- Assumptions 2 and 3 of HT imply Assumption 2 of the note, with `R = f(1, Gw)` and
`G̲ = G`. -/
theorem HTAssumption.toAssumption {G w : ℝ} {f : ℝ × ℝ → ℝ} (h : E.HTAssumption G w f) :
    E.Assumption ∧ E.autarkyRate = (f (1, G * w) : EReal) ∧ E.lowerGrowth = (G : EReal) := by
  sorry

/-- **Theorem 2 of HT.** Under Assumptions 1–3 of HT, if `f(1, Gw) < G_d < G`, then all
equilibria are asymptotically bubbly. -/
theorem HT_theorem_2 {G w : ℝ} {f : ℝ × ℝ → ℝ} (h : E.HTAssumption G w f)
    (h1 : (f (1, G * w) : EReal) < Gd E.D) (h2 : Gd E.D < G) :
    ∀ P, E.IsPricePath P → IsAsymptoticallyBubbly E.a E.D P := by
  obtain ⟨hA, hR, hG⟩ := h.toAssumption
  obtain ⟨ε, -, T, hP⟩ := E.bubble_necessity hA (hR ▸ h1) (hG ▸ h2)
  exact fun P hPP => (hP P hPP).2

end OLGEconomy

end BubbleNecessity
