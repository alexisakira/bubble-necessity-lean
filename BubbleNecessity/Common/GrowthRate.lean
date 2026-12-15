import BubbleNecessity.Common.BubbleCharacterization

/-!
# Growth rates, bubbly and fundamental equilibria

* `Gd D = limsup_{t→∞} D_t^{1/t}`, the dividend growth rate of HT. It is valued in `EReal`, so
  it is defined for every sequence (the real `limsup` is a junk value for unbounded sequences).
* `grossReturn D P`: the gross return `R_{t+1} = (P_{t+1} + D_{t+1}) / P_t`.
* `IsBubbly D P`: Definition 1 of HT, `P_0 > V_0`, for positive prices.
* `IsAsymptoticallyBubbly a D P`: Definition 2 of HT, bubbly with `liminf P_t / a_t > 0`.

The two lemmas `lt_Gd_iff` and `Gd_le_of_le_pow` translate `R < G_d` and `G_d ≤ R` into
statements about the sequence `D_t` that the proofs use.
-/

open Filter Topology

namespace BubbleNecessity

/-- The growth rate `limsup_{t→∞} x_t^{1/t}` of a nonnegative sequence, in `EReal`. -/
noncomputable def growthRate (x : ℕ → ℝ) : EReal :=
  limsup (fun t : ℕ => ((x t ^ ((t : ℝ)⁻¹) : ℝ) : EReal)) atTop

/-- The dividend growth rate `G_d = limsup_{t→∞} D_t^{1/t}`, eq. (20) of HT. -/
noncomputable abbrev Gd (D : ℕ → ℝ) : EReal := growthRate D

/-- The gross return `R_{t+1} = (P_{t+1} + D_{t+1}) / P_t`. The value at `t = 0` is not used. -/
noncomputable def grossReturn (D P : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => (P (t + 1) + D (t + 1)) / P t

/-- Definition 1 of HT: the equilibrium is *bubbly* if `P_0 > V_0`. We state it for positive
prices, where the Arrow–Debreu prices are `q_t = 1 / (R_1 ⋯ R_t)`. -/
def IsBubbly (D P : ℕ → ℝ) : Prop :=
  (∀ t, 0 < P t) ∧ fundValue (grossReturn D P) D 0 < P 0

/-- Definition 1 of HT: the equilibrium is *fundamental* if `P_t = V_t` for all `t`. -/
def IsFundamental (D P : ℕ → ℝ) : Prop :=
  (∀ t, 0 < P t) ∧ IsBubbleless (grossReturn D P) D P

/-- Definition 2 of HT: *asymptotically bubbly*, i.e. bubbly and `liminf P_t / a_t > 0`. -/
def IsAsymptoticallyBubbly (a D P : ℕ → ℝ) : Prop :=
  IsBubbly D P ∧ ∃ ε > 0, ∀ᶠ t in atTop, ε * a t ≤ P t

/-- `R < G_d` holds exactly when some `c > R` has `c^t < D_t` for infinitely many `t`. -/
lemma lt_Gd_iff {D : ℕ → ℝ} (hD : ∀ t, 0 ≤ D t) {R : ℝ} (hR : 0 ≤ R) :
    (R : EReal) < Gd D ↔ ∃ c > R, ∃ᶠ t in atTop, c ^ t < D t := by
  constructor
  · intro h
    obtain ⟨c, hRc, hcG⟩ := EReal.exists_between_coe_real h
    refine ⟨c, EReal.coe_lt_coe_iff.1 hRc, ?_⟩
    have hfreq : ∃ᶠ t in atTop, (c : EReal) < ((D t ^ ((t : ℝ)⁻¹) : ℝ) : EReal) :=
      frequently_lt_of_lt_limsup (by isBoundedDefault) hcG
    refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun t ⟨ht, ht1⟩ => ?_
    have hc0 : 0 ≤ c := hR.trans (EReal.coe_lt_coe_iff.1 hRc).le
    have := pow_lt_pow_left₀ (EReal.coe_lt_coe_iff.1 ht) hc0 (n := t) (by omega)
    rwa [Real.rpow_inv_natCast_pow (hD t) (by omega)] at this
  · rintro ⟨c, hRc, hfreq⟩
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hRc) ?_
    apply le_limsup_of_frequently_le _ (by isBoundedDefault)
    refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun t ⟨ht, ht1⟩ => ?_
    have hc0 : 0 ≤ c := hR.trans hRc.le
    have hct : 0 ≤ c ^ t := pow_nonneg hc0 t
    have := Real.rpow_le_rpow hct ht.le (inv_nonneg.2 (Nat.cast_nonneg t))
    rw [Real.pow_rpow_inv_natCast hc0 (by omega)] at this
    exact EReal.coe_le_coe_iff.2 this

/-- If `D_t ≤ C c^t` for all large `t`, then `G_d ≤ c`. -/
lemma Gd_le_of_le_pow {D : ℕ → ℝ} (hD : ∀ t, 0 ≤ D t) {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in atTop, D t ≤ C * c ^ t) : Gd D ≤ c := by
  set C' := max C 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlim : Tendsto (fun t : ℕ => C' ^ ((t : ℝ)⁻¹) * c) atTop (𝓝 c) := by
    have h1 : Tendsto (fun t : ℕ => ((t : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 := ((Real.continuousAt_const_rpow hC'pos.ne').tendsto.comp h1).mul_const c
    simpa using h2
  have hlimE : Tendsto (fun t : ℕ => ((C' ^ ((t : ℝ)⁻¹) * c : ℝ) : EReal)) atTop (𝓝 c) :=
    EReal.tendsto_coe.2 hlim
  rw [Gd, growthRate, ← hlimE.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [h, eventually_ge_atTop 1] with t ht ht1
  apply EReal.coe_le_coe_iff.2
  have hle : D t ≤ C' * c ^ t :=
    ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hc.le t))
  calc D t ^ ((t : ℝ)⁻¹) ≤ (C' * c ^ t) ^ ((t : ℝ)⁻¹) :=
        Real.rpow_le_rpow (hD t) hle (inv_nonneg.2 (Nat.cast_nonneg t))
    _ = C' ^ ((t : ℝ)⁻¹) * c := by
        rw [Real.mul_rpow hC'pos.le (pow_nonneg hc.le t),
          Real.pow_rpow_inv_natCast hc.le (by omega)]

/-- If `G_d < c`, then `D_t ≤ c'^t` for all large `t`, for some `c' < c`. -/
lemma exists_le_pow_of_Gd_lt {D : ℕ → ℝ} (hD : ∀ t, 0 ≤ D t) {c : ℝ}
    (h : Gd D < c) : ∃ c', 0 < c' ∧ c' < c ∧ ∀ᶠ t in atTop, D t ≤ c' ^ t := by
  obtain ⟨c', hGc', hc'c⟩ := EReal.exists_between_coe_real h
  have hev : ∀ᶠ t in atTop, ((D t ^ ((t : ℝ)⁻¹) : ℝ) : EReal) < c' :=
    eventually_lt_of_limsup_lt hGc' (by isBoundedDefault)
  obtain ⟨t₁, ht₁⟩ := hev.exists
  have hc'0 : 0 < c' :=
    lt_of_le_of_lt (Real.rpow_nonneg (hD t₁) _) (EReal.coe_lt_coe_iff.1 ht₁)
  refine ⟨c', hc'0, EReal.coe_lt_coe_iff.1 hc'c, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with t ht ht1
  have ht' := EReal.coe_lt_coe_iff.1 ht
  have h0 : 0 ≤ D t ^ ((t : ℝ)⁻¹) := Real.rpow_nonneg (hD t) _
  have := pow_le_pow_left₀ h0 ht'.le t
  rwa [Real.rpow_inv_natCast_pow (hD t) (by omega)] at this

/-- **Lemma A3 of HT, in general form.** If `G_d < c` and `a_{t+1} / a_t ≥ c` for all large
`t`, then `∑ D_t / a_t < ∞`. -/
lemma summable_div_of_Gd_lt {D a : ℕ → ℝ} (hD : ∀ t, 0 ≤ D t) (ha : ∀ t, 0 < a t) {c : ℝ}
    (hc : Gd D < c) (hg : ∀ᶠ t in atTop, c ≤ a (t + 1) / a t) :
    Summable fun t => D t / a t := by
  obtain ⟨c', hc'0, hc'c, hDc⟩ := exists_le_pow_of_Gd_lt hD hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hDc.and hg)
  have hc0 : 0 < c := hc'0.trans hc'c
  have hgrow : ∀ n, a N * c ^ n ≤ a (N + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := (hN (N + n) (by omega)).2
      have h2 := ha (N + n)
      rw [le_div_iff₀ h2] at h1
      calc a N * c ^ (n + 1) = c * (a N * c ^ n) := by ring
        _ ≤ c * a (N + n) := mul_le_mul_of_nonneg_left ih hc0.le
        _ ≤ a (N + (n + 1)) := by rw [← add_assoc]; linarith
  rw [← summable_nat_add_iff N]
  have hq : Summable fun n : ℕ => c' ^ N / a N * (c' / c) ^ n :=
    (summable_geometric_of_lt_one (div_nonneg hc'0.le hc0.le)
      ((div_lt_one hc0).2 hc'c)).mul_left _
  refine hq.of_nonneg_of_le (fun n => div_nonneg (hD _) (ha _).le) fun n => ?_
  have hDn := (hN (n + N) (by omega)).1
  have haN := ha N
  have han := hgrow n
  rw [add_comm N n] at han
  calc D (n + N) / a (n + N) ≤ c' ^ (n + N) / (a N * c ^ n) :=
        div_le_div₀ (by positivity) hDn (by positivity) han
    _ = c' ^ N / a N * (c' / c) ^ n := by
        rw [pow_add, div_pow]
        field_simp

/-- The gross return is positive when prices are positive. -/
lemma grossReturn_pos {D P : ℕ → ℝ} (hD : ∀ t, 0 ≤ D t) (hP : ∀ t, 0 < P t) (t : ℕ) :
    0 < grossReturn D P t := by
  cases t with
  | zero => simp [grossReturn]
  | succ t =>
    simp only [grossReturn]
    have := hP (t + 1); have := hD (t + 1); have := hP t
    positivity

/-- Positive prices satisfy the no-arbitrage condition with their own gross return. -/
lemma noArbitrage_grossReturn {D P : ℕ → ℝ} (hD : ∀ t, 0 ≤ D t) (hP : ∀ t, 0 < P t) :
    NoArbitrage (grossReturn D P) D P := by
  intro t
  have h1 : 0 < P (t + 1) + D (t + 1) := by linarith [hP (t + 1), hD (t + 1)]
  have h2 := hP t
  simp only [grossReturn]
  field_simp

/-- **Bubble from a lower bound on the price** (Lemma 1 of HT, as used in all necessity
proofs). If `P_t > 0` and `∑ D_t / P_t < ∞`, then the equilibrium is bubbly. -/
lemma isBubbly_of_summable {D P : ℕ → ℝ} (hD : ∀ t, 0 ≤ D t) (hP : ∀ t, 0 < P t)
    (hs : Summable fun t => D t / P t) : IsBubbly D P :=
  ⟨hP, (fundValue_lt_iff_summable (grossReturn_pos hD hP) hD (noArbitrage_grossReturn hD hP)
    hP 0).2 hs⟩

end BubbleNecessity
