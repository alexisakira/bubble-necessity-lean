import BubbleNecessity.Bewley.Model

/-!
# Counterexample to Theorem 5 of HT

Note, Proposition 3.2 (`prop:counterexample`). Let `γ = 1`, `β = 9/10`, `θ ∈ {1, 2}` with
probability `1/2` each, `A_t = 10 · 2^t`, and `D_t = 1`. All assumptions of Theorem 5 of HT
hold, with `G_d = 1`, `G = 2`, and `δ = 1/2` in Assumption 6. Yet there is an equilibrium with
`P_t ≤ 27/13` for all `t`, which is fundamental and asymptotically irrelevant.

Construction. For `θ̄ = 1 + x ∈ [1, 2]`, `ℛ(θ̄) = 1/2 + 1/θ̄` and `g(θ̄) = φ(x)` with
`φ(x) = x(3 + x) / (4(1 + x))`. The equilibrium conditions (34a) and (36) of HT become
`x_t = 9(1 + P_{t+1}) / (10 A_t)` and `P_t = A_t φ(x_t)`. So `P_t = B_t(P_{t+1})` with the
explicit backward map `B_t(P') = A_t φ(9(1 + P') / (10 A_t))`, which is increasing and maps
`[0, 27/13]` into itself (since `φ(x) ≤ 3x/4`). Iterating `B_t ∘ ⋯ ∘ B_{t+n-1}` from `0` gives
sequences that increase in `n`; their limits are an equilibrium path. This replaces the
nested-compact-sets argument of the note by a monotone limit.

Main results:
* `cex`: the economy.
* `counterexample`: Proposition 3.2 of the note, for equilibrium paths in the sense of
  Proposition 4 of HT. That agents optimize along this path is `cex_optimal`
  (`Bewley/CounterexampleOptimality.lean`), by Lemma 3.1 of the note.
* `HT_theorem_5_false`: Theorem 5 of HT, as stated, is false.
* `cex_autarkyRate`: the autarky interest rate of the example is `40/27 > G_d = 1`.
-/

open Set Filter Topology MeasureTheory

set_option maxHeartbeats 400000

namespace BubbleNecessity

/-- The shock distribution: `θ ∈ {1, 2}` with probability `1/2` each. -/
noncomputable def cexμ : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac 1 + (1 / 2 : ENNReal) • Measure.dirac 2

lemma cexμ_apply (s : Set ℝ) :
    cexμ s = (1 / 2 : ENNReal) * s.indicator 1 1 + (1 / 2 : ENNReal) * s.indicator 1 2 := by
  simp [cexμ, Measure.dirac_apply]

/-- The economy of Proposition 3.2 of the note. -/
noncomputable def cex : BewleyEconomy where
  β := 9 / 10
  γ := 1
  θL := 1
  θH := 2
  μ := cexμ
  A t := 10 * 2 ^ t
  D _ := 1
  β_pos := by norm_num
  β_lt_one := by norm_num
  γ_pos := by norm_num
  θL_pos := by norm_num
  θL_lt_θH := by norm_num
  isProb := ⟨by rw [cexμ_apply]; simp [ENNReal.inv_two_add_inv_two]⟩
  support := by rw [cexμ_apply]; simp
  A_pos t := by positivity
  D_nonneg _ := by norm_num

@[simp] lemma cex_β : cex.β = 9 / 10 := rfl
@[simp] lemma cex_γ : cex.γ = 1 := rfl
@[simp] lemma cex_θL : cex.θL = 1 := rfl
@[simp] lemma cex_θH : cex.θH = 2 := rfl
@[simp] lemma cex_μ : cex.μ = cexμ := rfl
@[simp] lemma cex_A (t : ℕ) : cex.A t = 10 * 2 ^ t := rfl
@[simp] lemma cex_D (t : ℕ) : cex.D t = 1 := rfl

/-- Integrals against `F`: `∫ f dF = f(1)/2 + f(2)/2`. -/
lemma cex_integral (f : ℝ → ℝ) : ∫ θ, f θ ∂cex.μ = f 1 / 2 + f 2 / 2 := by
  rw [cex_μ, cexμ, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp
  ring

lemma cex_meanθ : cex.meanθ = 3 / 2 := by
  rw [BewleyEconomy.meanθ, cex_integral]; norm_num

/-- For `θ̄ = 1 + x` with `0 ≤ x ≤ 1`, `ℛ(θ̄) = 1/2 + 1/(1 + x)`. -/
lemma cex_liq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : cex.liq (1 + x) = 1 / 2 + 1 / (1 + x) := by
  rw [BewleyEconomy.liq, cex_integral]
  have e1 : max 1 (1 / (1 + x)) = 1 := max_eq_left (by rw [div_le_one (by linarith)]; linarith)
  have e2 : max 1 (2 / (1 + x)) = 2 / (1 + x) :=
    max_eq_right (by rw [le_div_iff₀ (by linarith)]; linarith)
  rw [e1, e2]
  field_simp

/-- `φ(x) = x(3 + x) / (4(1 + x))`. -/
noncomputable def cexφ (x : ℝ) : ℝ := x * (3 + x) / (4 * (1 + x))

/-- For `θ̄ = 1 + x` with `0 ≤ x ≤ 1`, `g(θ̄) = φ(x)`. -/
lemma cex_g {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : cex.g (1 + x) = cexφ x := by
  rw [BewleyEconomy.g, cex_liq h0 h1, cex_integral, cex_γ]
  simp only [div_one, Real.rpow_one]
  have e1 : max 0 (1 + x - 1) = x := by rw [add_sub_cancel_left]; exact max_eq_right h0
  have e2 : max 0 (1 + x - 2) = 0 := max_eq_left (by linarith)
  rw [e1, e2, cexφ]
  field_simp
  ring

lemma cexφ_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ cexφ x := by unfold cexφ; positivity

lemma cexφ_pos {x : ℝ} (h : 0 < x) : 0 < cexφ x := by unfold cexφ; positivity

lemma cexφ_le {x : ℝ} (h : 0 ≤ x) : cexφ x ≤ 3 / 4 * x := by
  unfold cexφ
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]

lemma cexφ_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : cexφ x ≤ cexφ y := by
  unfold cexφ
  have hy : 0 ≤ y := hx.trans hxy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) (by positivity : (0 : ℝ) ≤ 3 + x + y + x * y)]

/-- The shock threshold `x_t = 9(1 + P_{t+1}) / (10 A_t)`, from (34a). -/
noncomputable def cexX (t : ℕ) (P' : ℝ) : ℝ := 9 * (1 + P') / (10 * cex.A t)

/-- The backward map `B_t(P') = A_t φ(9(1 + P') / (10 A_t))`. -/
noncomputable def cexB (t : ℕ) (P' : ℝ) : ℝ := cex.A t * cexφ (cexX t P')

/-- The bound `M = 27/13`. -/
noncomputable abbrev cexM : ℝ := 27 / 13

lemma cexX_nonneg (t : ℕ) {P' : ℝ} (h : 0 ≤ P') : 0 ≤ cexX t P' := by
  unfold cexX; rw [cex_A]; positivity

lemma cexX_le_one (t : ℕ) {P' : ℝ} (h : P' ≤ cexM) : cexX t P' ≤ 1 := by
  unfold cexM at h
  unfold cexX
  rw [cex_A, div_le_one (by positivity)]
  have : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  nlinarith

lemma cexB_nonneg (t : ℕ) {P' : ℝ} (h : 0 ≤ P') : 0 ≤ cexB t P' :=
  mul_nonneg (cex.A_pos t).le (cexφ_nonneg (cexX_nonneg t h))

lemma cexB_le (t : ℕ) {P' : ℝ} (h0 : 0 ≤ P') (h : P' ≤ cexM) : cexB t P' ≤ cexM := by
  have hA := cex.A_pos t
  calc cexB t P' ≤ cex.A t * (3 / 4 * cexX t P') :=
        mul_le_mul_of_nonneg_left (cexφ_le (cexX_nonneg t h0)) hA.le
    _ = 27 / 40 * (1 + P') := by unfold cexX; field_simp; ring
    _ ≤ cexM := by unfold cexM at h ⊢; linarith

lemma cexB_mono (t : ℕ) {P' Q' : ℝ} (h0 : 0 ≤ P') (h : P' ≤ Q') : cexB t P' ≤ cexB t Q' := by
  apply mul_le_mul_of_nonneg_left _ (cex.A_pos t).le
  apply cexφ_mono (cexX_nonneg t h0)
  unfold cexX
  rw [cex_A]
  gcongr

lemma continuous_cexB (t : ℕ) : ContinuousOn (cexB t) (Ici 0) := by
  have hA := cex.A_pos t
  unfold cexB cexφ cexX
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro P' hP'
  have : 0 ≤ 9 * (1 + P') / (10 * cex.A t) := by simp only [mem_Ici] at hP'; positivity
  positivity

/-- The backward iterates `B_t ∘ ⋯ ∘ B_{t+n-1}(0)`. -/
noncomputable def cexIter : ℕ → ℕ → ℝ
  | _, 0 => 0
  | t, n + 1 => cexB t (cexIter (t + 1) n)

lemma cexIter_mem (n : ℕ) : ∀ t, 0 ≤ cexIter t n ∧ cexIter t n ≤ cexM := by
  induction n with
  | zero => intro t; simp only [cexIter]; norm_num [cexM]
  | succ n ih =>
    intro t
    exact ⟨cexB_nonneg t (ih (t + 1)).1, cexB_le t (ih (t + 1)).1 (ih (t + 1)).2⟩

lemma cexIter_mono (n : ℕ) : ∀ t, cexIter t n ≤ cexIter t (n + 1) := by
  induction n with
  | zero => intro t; exact cexB_nonneg t le_rfl
  | succ n ih =>
    intro t
    exact cexB_mono t (cexIter_mem n (t + 1)).1 (ih (t + 1))

/-- The equilibrium price: the limit of the backward iterates. -/
noncomputable def cexP (t : ℕ) : ℝ := ⨆ n, cexIter t n

lemma tendsto_cexIter (t : ℕ) : Tendsto (fun n => cexIter t n) atTop (𝓝 (cexP t)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => cexIter_mono n t)
    ⟨cexM, by rintro _ ⟨n, rfl⟩; exact (cexIter_mem n t).2⟩

lemma cexP_mem (t : ℕ) : 0 ≤ cexP t ∧ cexP t ≤ cexM :=
  ⟨ge_of_tendsto' (tendsto_cexIter t) fun n => (cexIter_mem n t).1,
    le_of_tendsto' (tendsto_cexIter t) fun n => (cexIter_mem n t).2⟩

/-- `P_t = B_t(P_{t+1})`. -/
lemma cexP_eq (t : ℕ) : cexP t = cexB t (cexP (t + 1)) := by
  have h1 : Tendsto (fun n => cexIter t (n + 1)) atTop (𝓝 (cexP t)) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_cexIter t)
  have h2 : Tendsto (fun n => cexB t (cexIter (t + 1) n)) atTop (𝓝 (cexB t (cexP (t + 1)))) :=
    ((continuous_cexB t) _ (cexP_mem (t + 1)).1).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_cexIter (t + 1),
        Eventually.of_forall fun n => (cexIter_mem n (t + 1)).1⟩)
  exact tendsto_nhds_unique h1 h2

lemma cexP_pos (t : ℕ) : 0 < cexP t := by
  rw [cexP_eq]
  apply mul_pos (cex.A_pos t) (cexφ_pos _)
  unfold cexX
  have := (cexP_mem (t + 1)).1
  rw [cex_A]
  positivity

/-- The thresholds `θ̄_t = 1 + x_t`. -/
noncomputable def cexθ (t : ℕ) : ℝ := 1 + cexX t (cexP (t + 1))

lemma cex_isEquilibriumPath : cex.IsEquilibriumPath cexP cexθ := by
  intro t
  have hx0 := cexX_nonneg t (cexP_mem (t + 1)).1
  have hx1 := cexX_le_one t (cexP_mem (t + 1)).2
  refine ⟨⟨by simp only [cexθ, cex_θL]; linarith, by simp only [cexθ, cex_θH]; linarith⟩, ?_, ?_⟩
  · rw [cexθ, cex_g hx0 hx1, cex_γ, div_one, Real.rpow_one, cexP_eq, cexB]
  · rw [cexθ, cex_liq hx0 hx1, cexP_eq t, cexB, cex_β, cex_D]
    have hA := cex.A_pos t
    have hx : cexX t (cexP (t + 1)) = 9 * (1 + cexP (t + 1)) / (10 * cex.A t) := rfl
    set x := cexX t (cexP (t + 1))
    have hP' : cexP (t + 1) + 1 = 10 * cex.A t * x / 9 := by rw [hx]; field_simp; ring
    rw [hP', cexφ, cex_A, cex_A, pow_succ]
    field_simp
    ring

/-- **Proposition 3.2 of the note.** The example satisfies Assumption 6 of HT with `δ = 1/2`
and (37) of HT with `G_d = 1`, `G = 2`, yet it has a fundamental, asymptotically irrelevant
equilibrium with `P_t ≤ 27/13`. -/
theorem counterexample :
    cex.HTAssumption6 (1 / 2) ∧ Gd cex.D = 1 ∧ cex.lowerGrowth = 2 ∧
      ∃ P θbar, cex.IsEquilibriumPath P θbar ∧ (∀ t, P t ≤ 27 / 13) ∧
        IsFundamental cex.D P ∧ Tendsto (fun t => P t / cex.A t) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_, cexP, cexθ, cex_isEquilibriumPath, fun t => (cexP_mem t).2, ?_, ?_⟩
  · -- Assumption 6 of HT
    refine ⟨by norm_num, ?_, ?_, ?_⟩ <;>
      simp only [cex_μ, cex_θL, cexμ_apply] <;> norm_num [indicator]
  · -- `G_d = 1`
    have : (fun t : ℕ => (((cex.D t) ^ ((t : ℝ)⁻¹) : ℝ) : EReal)) = fun _ => 1 := by
      funext t; simp
    rw [Gd, growthRate, this, limsup_const]
  · -- `G = 2`
    have h10 : Tendsto (fun t : ℕ => (10 : ℝ) ^ ((t : ℝ)⁻¹) * 2) atTop (𝓝 2) := by
      have h1 : Tendsto (fun t : ℕ => ((t : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 := ((Real.continuousAt_const_rpow (by norm_num : (10 : ℝ) ≠ 0)).tendsto.comp
        h1).mul_const 2
      simpa using h2
    have heq : (fun t : ℕ => (10 : ℝ) ^ ((t : ℝ)⁻¹) * 2) =ᶠ[atTop]
        fun t : ℕ => cex.A t ^ (1 / (cex.γ * t)) := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      rw [cex_A, cex_γ, one_mul, one_div, Real.mul_rpow (by norm_num) (by positivity),
        Real.pow_rpow_inv_natCast (by norm_num) (by omega)]
    have hlim := EReal.tendsto_coe.2 (h10.congr' heq)
    rw [BewleyEconomy.lowerGrowth, hlim.liminf_eq]
    norm_cast
  · -- fundamental: `∑ D_t / P_t = ∞` since `P_t ≤ 27/13`
    refine ⟨cexP_pos, (isBubbleless_iff_not_summable
      (grossReturn_pos cex.D_nonneg cexP_pos) cex.D_nonneg
      (noArbitrage_grossReturn cex.D_nonneg cexP_pos) cexP_pos).2 fun hs => ?_⟩
    have h0 := hs.tendsto_atTop_zero
    have hge : ∀ t, (13 / 27 : ℝ) ≤ cex.D t / cexP t := by
      intro t
      rw [cex_D, le_div_iff₀ (cexP_pos t)]
      have := (cexP_mem t).2
      unfold cexM at this
      linarith
    have := ge_of_tendsto' h0 hge
    norm_num at this
  · -- `P_t / A_t → 0`
    have hA : Tendsto (fun t : ℕ => cex.A t) atTop atTop := by
      simp only [cex_A]
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
    refine squeeze_zero (fun t => div_nonneg (cexP_mem t).1 (cex.A_pos t).le)
      (fun t => div_le_div_of_nonneg_right (cexP_mem t).2 (cex.A_pos t).le)
      (tendsto_const_nhds.div_atTop hA)

/-- **Theorem 5 of HT is false**: Assumption 6 and `0 < G_d < G` do not imply that all
equilibria are asymptotically bubbly. -/
theorem HT_theorem_5_false :
    ¬ ∀ E : BewleyEconomy, (∃ δ, E.HTAssumption6 δ) → 0 < Gd E.D → Gd E.D < E.lowerGrowth →
      ∀ P θbar, E.IsEquilibriumPath P θbar → E.IsAsymptoticallyBubbly P := by
  intro H
  obtain ⟨hA6, hGd, hG2, P, θbar, hpath, -, hfund, -⟩ := counterexample
  have h := H cex ⟨1 / 2, hA6⟩ (by rw [hGd]; exact zero_lt_one)
    (by rw [hGd, hG2]; exact_mod_cast (by norm_num : (1 : ℝ) < 2)) P θbar hpath
  have hV := fundValue_eq_of_isBubbleless hfund.2 0
  have hlt := h.1.2
  rw [hV] at hlt
  exact lt_irrefl _ hlt

/-- In the example, the autarky interest rate `G^γ θ_L / (β E[θ])` of Theorem 1 of the note
is `40/27 > G_d = 1`. -/
theorem cex_autarkyRate : (2 : ℝ) ^ cex.γ * cex.θL / (cex.β * cex.meanθ) = 40 / 27 := by
  rw [cex_meanθ, cex_γ, cex_θL, cex_β, Real.rpow_one]
  norm_num

end BubbleNecessity
