import BubbleNecessity.Examples.LogUtility

/-!
# Textbook endowment economy (Proposition 1 of HT)

The young are endowed with `a_t > 0`, the old with nothing, and the asset pays `D_t > 0`. The young
have utility `(1 - β) log y + β log z`. An equilibrium is a price sequence such that buying the
whole asset is optimal for every generation (asset market clearing); commodity market clearing
then holds by the budget constraints.
-/

open Real Set Filter

namespace BubbleNecessity

/-- The textbook endowment economy of §3.1 of HT. -/
structure TextbookEconomy where
  β : ℝ
  a : ℕ → ℝ
  D : ℕ → ℝ
  β_pos : 0 < β
  β_lt_one : β < 1
  a_pos : ∀ t, 0 < a t
  D_pos : ∀ t, 0 < D t

namespace TextbookEconomy

variable (E : TextbookEconomy)

/-- Equilibrium: `x_t = 1` solves the problem of the young of every generation. -/
def IsEquilibrium (P : ℕ → ℝ) : Prop :=
  ∀ t, IsLogOptimal E.β (E.a t) (P t) (P (t + 1) + E.D (t + 1)) 1

/-- In equilibrium, `P_t = β a_t`. -/
lemma eq_of_isEquilibrium {P : ℕ → ℝ} (hP : E.IsEquilibrium P) (t : ℕ) : P t = E.β * E.a t := by
  have hR : 0 < P (t + 1) + E.D (t + 1) := by have := (hP t).2.1; linarith
  exact (isLogOptimal_one_iff E.β_pos E.β_lt_one (E.a_pos t) hR).1 (hP t)

/-- **Proposition 1 of HT.** There is a unique equilibrium, and its price has a bubble iff
`∑ D_t / a_t < ∞`. -/
theorem proposition_1 :
    (∃! P, E.IsEquilibrium P) ∧
      ∀ P, E.IsEquilibrium P → (IsBubbly E.D P ↔ Summable fun t => E.D t / E.a t) := by
  refine ⟨⟨fun t => E.β * E.a t, fun t => ?_, fun P hP => funext (E.eq_of_isEquilibrium hP)⟩,
    fun P hP => ?_⟩
  · have hR : 0 < E.β * E.a (t + 1) + E.D (t + 1) :=
      add_pos (mul_pos E.β_pos (E.a_pos _)) (E.D_pos _)
    exact (isLogOptimal_one_iff E.β_pos E.β_lt_one (E.a_pos t) hR).2 rfl
  · have hPeq := E.eq_of_isEquilibrium hP
    have hPpos : ∀ t, 0 < P t := fun t => by rw [hPeq]; exact mul_pos E.β_pos (E.a_pos t)
    rw [isBubbly_iff_summable (fun t => (E.D_pos t).le) hPpos]
    have : (fun t => E.D t / P t) = fun t => E.β⁻¹ * (E.D t / E.a t) := by
      funext t; rw [hPeq]; field_simp
    rw [this, summable_mul_left_iff (inv_ne_zero E.β_pos.ne')]

end TextbookEconomy

end BubbleNecessity
