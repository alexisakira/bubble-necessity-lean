import BubbleNecessity.AutarkyTrap

/-!
# The OLG model in reduced form

HT §IV and Appendix A2, note §5. The young at `t` are endowed with `a_t > 0`, the old with
`b_t ≥ 0`, and the asset pays `D_t ≥ 0`. Preferences enter only through the forward rate
functions `f_t(y, z) = 1 / M_t(a_t y, a_t z)` of eq. (17) of HT, where `M_t` is the marginal
rate of substitution (13). Here `f_t` is a primitive; the link to utility functions `U_t`
(Assumption 1 of HT) is in `OLG/Utility.lean` (to do).

Equilibrium prices satisfy (14) of HT. We use only the part of (14) that the necessity proof
needs: `0 ≤ P_t ≤ a_t`, and if `P_t < a_t` then `P_t = M_t(y_t, z_{t+1}) (P_{t+1} + D_{t+1})`,
written as `f_t(y_t / a_t, z_{t+1} / a_t) P_t = P_{t+1} + D_{t+1}` with
`(y_t, z_{t+1}) = (a_t - P_t, b_{t+1} + P_{t+1} + D_{t+1})`.
-/

open Set Filter Topology

namespace BubbleNecessity

/-- An OLG economy in reduced form: endowments, dividends, and forward rate functions. -/
structure OLGEconomy where
  /-- endowment of the young -/
  a : ℕ → ℝ
  /-- endowment of the old -/
  b : ℕ → ℝ
  /-- dividend -/
  D : ℕ → ℝ
  /-- forward rate function `f_t(y, z) = 1 / M_t(a_t y, a_t z)`, eq. (17) of HT -/
  f : ℕ → ℝ × ℝ → ℝ
  a_pos : ∀ t, 0 < a t
  b_nonneg : ∀ t, 0 ≤ b t
  D_nonneg : ∀ t, 0 ≤ D t
  /-- `f_t = 1 / M_t ≥ 0` on `ℝ₊₊ × ℝ₊` -/
  f_nonneg : ∀ t, ∀ x ∈ Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ), 0 ≤ f t x

namespace OLGEconomy

variable (E : OLGEconomy)

/-- Growth rate of the endowment of the young, `G_t = a_{t+1} / a_t`. -/
noncomputable def G (t : ℕ) : ℝ := E.a (t + 1) / E.a t

/-- Old-to-young endowment ratio, `w_t = b_t / a_t`. -/
noncomputable def w (t : ℕ) : ℝ := E.b t / E.a t

/-- The domain `ℝ₊₊ × ℝ₊` of the forward rate functions. -/
def dom : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ici 0

/-- Equilibrium prices, in the form (14) of HT. -/
def IsPricePath (P : ℕ → ℝ) : Prop :=
  ∀ t, 0 ≤ P t ∧ P t ≤ E.a t ∧
    (P t < E.a t → E.f t ((E.a t - P t) / E.a t,
      (E.b (t + 1) + P (t + 1) + E.D (t + 1)) / E.a t) * P t = P (t + 1) + E.D (t + 1))

/-- Assumption 2 of the note, which replaces Assumptions 2 and 3 of HT: `G_t` and `w_t` are
bounded, `liminf G_t > 0`, each `f_t` is continuous, and on each compact subset of the
domain the `f_t` are eventually uniformly bounded and asymptotically equicontinuous. -/
structure Assumption : Prop where
  G_bdd : BddAbove (range E.G)
  w_bdd : BddAbove (range E.w)
  liminf_G_pos : (0 : EReal) < liminf (fun t => (E.G t : EReal)) atTop
  f_cont : ∀ t, ContinuousOn (E.f t) dom
  f_bdd : ∀ K ⊆ dom, IsCompact K → ∃ r T, ∀ t ≥ T, ∀ x ∈ K, E.f t x ≤ r
  f_equicont : ∀ K ⊆ dom, IsCompact K → ∀ η > 0, ∃ δ > 0, ∃ T, ∀ t ≥ T, ∀ x ∈ K, ∀ y ∈ K,
    |x.1 - y.1| ≤ δ → |x.2 - y.2| ≤ δ → |E.f t x - E.f t y| ≤ η

/-- The autarky interest rate `R = limsup_t f_t(1, G_t w_{t+1})`, eq. (5.1) of the note.
At autarky, generation `t` consumes `(a_t, b_{t+1}) = a_t (1, G_t w_{t+1})`.

The note (and (A4) of HT) writes `G_{t+1}` for `G_t` here and in (5.3), with
`G_t = a_{t+1} / a_t`. This index slip does not matter under Assumptions 2 and 3 of HT, where
`G_t` converges, but it does under Assumption 2 of the note. -/
noncomputable def autarkyRate : EReal :=
  limsup (fun t => (E.f t (1, E.G t * E.w (t + 1)) : EReal)) atTop

/-- `G̲ = liminf_t G_t`. -/
noncomputable def lowerGrowth : EReal := liminf (fun t => (E.G t : EReal)) atTop

lemma G_pos (t : ℕ) : 0 < E.G t := div_pos (E.a_pos _) (E.a_pos _)

lemma w_nonneg (t : ℕ) : 0 ≤ E.w t := div_nonneg (E.b_nonneg _) (E.a_pos _).le

/-- `G_t w_{t+1} = b_{t+1} / a_t`. -/
lemma G_mul_w (t : ℕ) : E.G t * E.w (t + 1) = E.b (t + 1) / E.a t := by
  have := E.a_pos t
  have := E.a_pos (t + 1)
  unfold G w
  field_simp

/-- **Lemma A3 of HT.** If `G_d < G̲`, then `∑ D_t / a_t < ∞`. -/
lemma summable_D_div_a (hG : Gd E.D < E.lowerGrowth) : Summable fun t => E.D t / E.a t := by
  obtain ⟨c, hc1, hc2⟩ := EReal.exists_between_coe_real hG
  obtain ⟨c', hc'0, hc'c, hD⟩ := exists_le_pow_of_Gd_lt E.D_nonneg hc1
  have hGev : ∀ᶠ t in atTop, c < E.G t :=
    (eventually_lt_of_lt_liminf hc2 (by isBoundedDefault)).mono fun t ht =>
      EReal.coe_lt_coe_iff.1 ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hD.and hGev)
  have hc0 : 0 < c := hc'0.trans hc'c
  have ha : ∀ n, E.a N * c ^ n ≤ E.a (N + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := (hN (N + n) (by omega)).2
      have h2 := E.a_pos (N + n)
      have h3 : c * E.a (N + n) ≤ E.a (N + n + 1) := by
        unfold G at h1
        rw [lt_div_iff₀ h2] at h1
        linarith
      calc E.a N * c ^ (n + 1) = c * (E.a N * c ^ n) := by ring
        _ ≤ c * E.a (N + n) := mul_le_mul_of_nonneg_left ih hc0.le
        _ ≤ E.a (N + (n + 1)) := by rw [← add_assoc]; exact h3
  rw [← summable_nat_add_iff N]
  have hq : Summable fun n : ℕ => c' ^ N / E.a N * (c' / c) ^ n :=
    (summable_geometric_of_lt_one (div_nonneg hc'0.le hc0.le)
      ((div_lt_one hc0).2 hc'c)).mul_left _
  refine hq.of_nonneg_of_le (fun n => div_nonneg (E.D_nonneg _) (E.a_pos _).le) fun n => ?_
  have hDn := (hN (n + N) (by omega)).1
  have haN := E.a_pos N
  have han := ha n
  rw [add_comm N n] at han
  calc E.D (n + N) / E.a (n + N) ≤ c' ^ (n + N) / (E.a N * c ^ n) :=
        div_le_div₀ (by positivity) hDn (by positivity) han
    _ = c' ^ N / E.a N * (c' / c) ^ n := by
        rw [pow_add, div_pow]
        field_simp

end OLGEconomy

end BubbleNecessity
