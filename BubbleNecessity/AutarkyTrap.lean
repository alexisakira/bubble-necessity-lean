import BubbleNecessity.Common.GrowthRate

/-!
# The autarky trap lemma

Note, Lemma 2.1 (`lem:trap`). Let `P_t, D_t ≥ 0` and `R̄ > 0`. If `P_{t+1} + D_{t+1} ≤ R̄ P_t`
for all `t ≥ t₀`, then `limsup D_t^{1/t} ≤ R̄`.

Proof. `P_{t+1} ≤ R̄ P_t`, so `P_t ≤ R̄^{t-t₀} P_{t₀}`, and `D_t ≤ R̄ P_{t-1} ≤ R̄^{t-t₀} P_{t₀}`.

Main results:
* `autarky_trap_bound`: the explicit bound `D_t ≤ R̄^{t - t₀} P_{t₀}` for `t > t₀`.
* `autarky_trap`: `G_d ≤ R̄`.
-/

namespace BubbleNecessity

variable {P D : ℕ → ℝ} {Rbar : ℝ} {t₀ : ℕ}

/-- The price is trapped: `P_{t₀+n} ≤ R̄^n P_{t₀}`. -/
lemma autarky_trap_price (hRbar : 0 ≤ Rbar) (hD : ∀ t, 0 ≤ D t)
    (h : ∀ t ≥ t₀, P (t + 1) + D (t + 1) ≤ Rbar * P t) (n : ℕ) :
    P (t₀ + n) ≤ Rbar ^ n * P t₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h (t₀ + n) (by omega)
    have h2 := hD (t₀ + n + 1)
    calc P (t₀ + (n + 1)) = P (t₀ + n + 1) := by rw [add_assoc]
      _ ≤ Rbar * P (t₀ + n) := by linarith
      _ ≤ Rbar * (Rbar ^ n * P t₀) := mul_le_mul_of_nonneg_left ih hRbar
      _ = Rbar ^ (n + 1) * P t₀ := by ring

/-- The explicit form of the autarky trap: `D_{t₀+n+1} ≤ R̄^{n+1} P_{t₀}`. -/
lemma autarky_trap_bound (hRbar : 0 ≤ Rbar) (hP : ∀ t, 0 ≤ P t) (hD : ∀ t, 0 ≤ D t)
    (h : ∀ t ≥ t₀, P (t + 1) + D (t + 1) ≤ Rbar * P t) (n : ℕ) :
    D (t₀ + n + 1) ≤ Rbar ^ (n + 1) * P t₀ := by
  have h1 := h (t₀ + n) (by omega)
  have h2 := hP (t₀ + n + 1)
  calc D (t₀ + n + 1) ≤ Rbar * P (t₀ + n) := by linarith
    _ ≤ Rbar * (Rbar ^ n * P t₀) :=
        mul_le_mul_of_nonneg_left (autarky_trap_price hRbar hD h n) hRbar
    _ = Rbar ^ (n + 1) * P t₀ := by ring

/-- **Autarky trap lemma** (note, Lemma 2.1). If `P_{t+1} + D_{t+1} ≤ R̄ P_t` for all `t ≥ t₀`,
then `G_d = limsup D_t^{1/t} ≤ R̄`. -/
theorem autarky_trap (hRbar : 0 < Rbar) (hP : ∀ t, 0 ≤ P t) (hD : ∀ t, 0 ≤ D t)
    (h : ∀ t ≥ t₀, P (t + 1) + D (t + 1) ≤ Rbar * P t) : Gd D ≤ Rbar := by
  apply Gd_le_of_le_pow hD hRbar (C := P t₀ / Rbar ^ t₀)
  rw [Filter.eventually_atTop]
  refine ⟨t₀ + 1, fun t ht => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, t = t₀ + n + 1 := ⟨t - t₀ - 1, by omega⟩
  have hb := autarky_trap_bound hRbar.le hP hD h n
  have hpow : Rbar ^ (t₀ + n + 1) = Rbar ^ t₀ * Rbar ^ (n + 1) := by ring
  rw [hpow, div_mul_eq_mul_div, mul_comm (Rbar ^ t₀), ← mul_assoc,
    mul_div_assoc, div_self (pow_pos hRbar t₀).ne', mul_one, mul_comm]
  exact hb

end BubbleNecessity
