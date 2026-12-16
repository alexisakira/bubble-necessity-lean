import BubbleNecessity.Bewley.Optimality

/-!
# Necessity of the equilibrium system (Proposition 4 of HT, lighter version)

Proposition 4 of HT characterizes equilibria by (34a) and (36). Lemma 3.1 of the note
(`Bewley/Optimality.lean`) gives sufficiency. Here we prove the two necessity steps for agents
who follow the threshold rule: they hold wealth `w*_t = (θ̄_t / κ_t)^{1/γ}` and consume
`c_t(θ) = min{(θ / κ_t)^{1/γ}, w*_t}` (the plan `candidate θ P θbar`, for any `θ̄_t > 0`).

* `proposition_4_foc`: if this plan is optimal, then (34a) of HT holds. The proof compares the
  plan with one that changes wealth (and the rule) in a single period `s`: by the telescoping
  identity only period `s` changes, and the tangent bound of Lemma 3.1 shows that
  `κ_s ℛ(θ̄') ≤ 1 / A_s` for `θ̄' > θ̄_s` and `≥` for `θ̄' < θ̄_s`. Continuity of `ℛ` gives
  equality.
* `proposition_4_clearing`: given (34a), market clearing `E[x*_t] = 1` is equivalent to (36).

Not formalized: that all agents choose the same wealth and that optimal consumption follows the
threshold rule (the Euler-equation part of the proof of Proposition 4 of HT).
-/

open Real Set Filter Topology MeasureTheory

namespace BubbleNecessity

namespace BewleyEconomy

variable (E : BewleyEconomy)

/-- `ℛ` is continuous on `[a, b]` for any `a > 0` (dominated convergence). -/
lemma continuousOn_liq_Icc {a b : ℝ} (ha : 0 < a) : ContinuousOn E.liq (Icc a b) := by
  have hθL := E.θL_pos
  apply continuousOn_of_dominated (bound := fun _ => max 1 (E.θH / a))
  · intro θbar _
    exact (continuous_const.max (continuous_id.div_const _)).aestronglyMeasurable
  · intro θbar hθbar
    filter_upwards [E.ae_mem] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left zero_le_one)]
    exact max_le_max le_rfl
      (div_le_div₀ (hθL.le.trans (hθ.1.trans hθ.2)) hθ.2 ha hθbar.1)
  · exact integrable_const _
  · exact Eventually.of_forall fun θ => continuousOn_const.sup
      (continuousOn_const.div continuousOn_id fun x hx => (ha.trans_le hx.1).ne')

lemma continuousAt_liq {θbar : ℝ} (h : 0 < θbar) : ContinuousAt E.liq θbar :=
  (E.continuousOn_liq_Icc (a := θbar / 2) (b := 2 * θbar) (by linarith)).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- A function continuous on `[θ_L, θ_H]` is `F`-integrable. -/
lemma integrable_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc E.θL E.θH)) :
    Integrable f E.μ := by
  have h := hf.integrableOn_compact (μ := E.μ) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem E.ae_mem] at h

/-- (34a) of HT is equivalent to `κ_t ℛ(θ̄_t) = 1 / A_t`. -/
lemma h34a_iff {P : ℕ → ℝ} (hP : ∀ t, 0 < P t) (θbar : ℝ) (t : ℕ) :
    E.A (t + 1) * P t = E.β * E.A t * E.liq θbar * (P (t + 1) + E.D (t + 1)) ↔
      E.κ P t * E.liq θbar = 1 / E.A t := by
  have := E.A_pos t; have := E.A_pos (t + 1); have := hP t
  unfold κ
  constructor
  · intro h; field_simp; linear_combination -h
  · intro h; field_simp at h; linear_combination -h

/-! ## Market clearing -/

/-- **Proposition 4 of HT, market clearing.** Given (34a) of HT, market clearing for the
threshold rule, `E[x*_t] = ∫ (w*_t - c*_t(θ)) / P_t dF(θ) = 1`, is equivalent to (36) of HT,
`P_t = A_t^{1/γ} g(θ̄_t)`. -/
theorem proposition_4_clearing {P θbar : ℕ → ℝ} (hP : ∀ t, 0 < P t) (hθbar : ∀ t, 0 < θbar t)
    {t : ℕ}
    (h34a : E.A (t + 1) * P t = E.β * E.A t * E.liq (θbar t) * (P (t + 1) + E.D (t + 1))) :
    ∫ y, (E.wstar P θbar t - E.cstar P θbar t y) / P t ∂E.μ = 1 ↔
      P t = E.A t ^ (1 / E.γ) * E.g (θbar t) := by
  set p := 1 / E.γ with hp
  have hκ := κ_pos (E := E) hP t
  have hA := E.A_pos t
  have hL : 0 < E.liq (θbar t) := lt_of_lt_of_le one_pos (E.one_le_liq (hθbar t))
  have hinv : (E.κ P t)⁻¹ = E.A t * E.liq (θbar t) := by
    have := ((E.h34a_iff hP (θbar t) t).1 h34a)
    field_simp at this ⊢
    linarith
  have hk : 0 < E.κ P t ^ p := rpow_pos_of_pos hκ p
  have hpt : ∀ᵐ y ∂E.μ, E.wstar P θbar t - E.cstar P θbar t y =
      E.A t ^ p * E.liq (θbar t) ^ p * max 0 (θbar t ^ p - y ^ p) := by
    filter_upwards [E.ae_mem] with y hy
    have hy0 : 0 ≤ y := E.θL_pos.le.trans hy.1
    have h1 : E.wstar P θbar t - E.cstar P θbar t y =
        max 0 (E.wstar P θbar t - (y / E.κ P t) ^ p) := by
      rw [cstar]
      rcases le_total ((y / E.κ P t) ^ p) (E.wstar P θbar t) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]
      · rw [min_eq_right h, max_eq_left (by linarith), sub_self]
    have h2 : E.wstar P θbar t - (y / E.κ P t) ^ p =
        (θbar t ^ p - y ^ p) * (E.κ P t)⁻¹ ^ p := by
      rw [wstar, div_rpow (hθbar t).le hκ.le, div_rpow hy0 hκ.le, inv_rpow hκ.le]
      field_simp
      rw [hp]; ring
    rw [h1, h2, hinv, mul_rpow hA.le hL.le,
      mul_comm (E.A t ^ p * E.liq (θbar t) ^ p) (max 0 _), max_mul_of_nonneg _ _ (by positivity),
      zero_mul]
  have hint : ∫ y, (E.wstar P θbar t - E.cstar P θbar t y) ∂E.μ =
      E.A t ^ p * E.g (θbar t) := by
    rw [integral_congr_ae hpt, integral_const_mul, g]
    ring
  rw [integral_div, hint, div_eq_one_iff_eq (hP t).ne', eq_comm]

/-! ## The first-order condition -/

variable {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} {θ : ℕ → Ω → ℝ}

/-- A plan is optimal if it is feasible and no feasible plan does better by more than `ε` at
arbitrarily late horizons (a weak criterion, which makes the necessity result strong). By
Lemma 3.1 of the note, the candidate plan is optimal in this sense. -/
def IsOptimal (ℙ : Measure Ω) (θ : ℕ → Ω → ℝ) (P : ℕ → ℝ) (x0 : ℝ) (p : Plan Ω) : Prop :=
  E.Feasible ℙ θ P p ∧ ∀ p', E.Feasible ℙ θ P p' → ∀ ε > 0, ∃ᶠ T in atTop,
    E.J ℙ θ P x0 p' T ≤ E.J ℙ θ P x0 p T + ε

variable {E} {P θbar : ℕ → ℝ}

lemma Vstar_congr {θbar' : ℕ → ℝ} {t : ℕ} (h : θbar t = θbar' t) :
    E.Vstar P θbar t = E.Vstar P θbar' t := by
  simp only [Vstar, hstar, cstar, wstar, h]

lemma candidate_x_congr {θbar' : ℕ → ℝ} {t : ℕ} (h : θbar t = θbar' t) :
    (E.candidate θ P θbar).x t = (E.candidate θ P θbar').x t := by
  funext ω; simp only [candidate, cstar, wstar, h]

lemma integral_gmarg_eq (t : ℕ) : ∫ y, E.gmarg P θbar t y ∂E.μ = E.κ P t * E.liq (θbar t) := by
  rw [liq, ← integral_const_mul]; rfl

/-- The candidate's period-`s` value as a function of the threshold. -/
lemma Vstar_le_of_isOptimal [IsProbabilityMeasure ℙ] (hS : E.Shocks ℙ θ) (hP : ∀ t, 0 < P t)
    (hθbar : ∀ t, 0 < θbar t) {x0 : ℝ} (hopt : E.IsOptimal ℙ θ P x0 (E.candidate θ P θbar))
    (s : ℕ) {θ' : ℝ} (hθ' : 0 < θ') :
    E.Vstar P (Function.update θbar s θ') s ≤ E.Vstar P θbar s := by
  set θbar' := Function.update θbar s θ'
  have hθbar' : ∀ t, 0 < θbar' t := fun t => by
    by_cases h : t = s
    · subst h; simp [θbar', hθ']
    · simp only [θbar', Function.update_of_ne h]; exact hθbar t
  have hf := candidate_feasible hS hP hθbar
  have hf' := candidate_feasible hS hP hθbar'
  have hVc : ∀ (θb : ℕ → ℝ), (∀ t, 0 < θb t) → ∀ t,
      ∫ ω, bracket (E := E) (θ := θ) P (E.candidate θ P θb) t ω ∂ℙ = E.Vstar P θb t :=
    fun θb hθb t => (hS.integrable_comp t (continuousOn_hstar hP hθb t)).2
  -- for `T > s`, only period `s` differs
  have hdiff : ∀ T, s < T → E.J ℙ θ P x0 (E.candidate θ P θbar') T =
      E.J ℙ θ P x0 (E.candidate θ P θbar) T +
        E.β ^ s * (E.Vstar P θbar' s - E.Vstar P θbar s) := by
    intro T hT
    have hTs : θbar T = θbar' T := by simp [θbar', Function.update_of_ne hT.ne']
    rw [J_eq hP hf', J_eq hP hf, candidate_x_congr (θ := θ) (P := P) hTs]
    simp only [hVc θbar hθbar, hVc θbar' hθbar']
    have hsum : ∑ t ∈ Finset.range (T + 1), E.β ^ t * E.Vstar P θbar' t -
        ∑ t ∈ Finset.range (T + 1), E.β ^ t * E.Vstar P θbar t =
        E.β ^ s * (E.Vstar P θbar' s - E.Vstar P θbar s) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single s]
      · ring
      · intro t _ hts
        rw [Vstar_congr (θbar := θbar') (θbar' := θbar)
          (by simp [θbar', Function.update_of_ne hts])]
        ring
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    linarith
  have hβ : 0 < E.β ^ s := pow_pos E.β_pos s
  by_contra hlt
  push Not at hlt
  set d := E.β ^ s * (E.Vstar P θbar' s - E.Vstar P θbar s)
  have hd : 0 < d := mul_pos hβ (by linarith)
  have hfreq := hopt.2 _ hf' (d / 2) (by linarith)
  obtain ⟨T, hJ, hT⟩ := (hfreq.and_eventually (eventually_gt_atTop s)).exists
  rw [hdiff T hT] at hJ
  linarith

/-- **Proposition 4 of HT, first-order condition.** If the threshold plan with thresholds
`θ̄_t > 0` (wealth `w*_t = (θ̄_t / κ_t)^{1/γ}`) is optimal, then (34a) of HT holds. -/
theorem proposition_4_foc [IsProbabilityMeasure ℙ] (hS : E.Shocks ℙ θ) (hP : ∀ t, 0 < P t)
    (hθbar : ∀ t, 0 < θbar t) {x0 : ℝ} (hopt : E.IsOptimal ℙ θ P x0 (E.candidate θ P θbar))
    (t : ℕ) :
    E.A (t + 1) * P t = E.β * E.A t * E.liq (θbar t) * (P (t + 1) + E.D (t + 1)) := by
  rw [E.h34a_iff hP]
  have hκ := κ_pos (E := E) hP t
  -- the tangent bound: `(κ ℛ(θ̄') - 1/A)(w* - w*') ≥ 0` for every `θ̄' > 0`
  have key : ∀ θ' > 0, 0 ≤ (E.κ P t * E.liq θ' - 1 / E.A t) *
      (E.wstar P θbar t - E.wstar P (Function.update θbar t θ') t) := by
    intro θ' hθ'
    set θbar' := Function.update θbar t θ'
    have hθbar' : ∀ u, 0 < θbar' u := fun u => by
      by_cases h : u = t
      · subst h; simp [θbar', hθ']
      · simp only [θbar', Function.update_of_ne h]; exact hθbar u
    have hle := Vstar_le_of_isOptimal hS hP hθbar hopt t hθ'
    have hpt : ∀ᵐ y ∂E.μ, E.hstar P θbar t y ≤ E.hstar P θbar' t y +
        (E.gmarg P θbar' t y - 1 / E.A t) * (E.wstar P θbar t - E.wstar P θbar' t) := by
      filter_upwards [E.ae_mem] with y hy
      exact bracket_le hP hθbar' t hy (cstar_le t y)
        ⟨(cstar_pos hP hθbar t hy).le, fun _ => cstar_pos hP hθbar t hy⟩
    have hh := E.integrable_of_continuousOn (continuousOn_hstar hP hθbar t)
    have hh' := E.integrable_of_continuousOn (continuousOn_hstar hP hθbar' t)
    have hg' : Integrable (E.gmarg P θbar' t) E.μ :=
      E.integrable_of_continuousOn (continuous_gmarg t).continuousOn
    have hX : Integrable (fun y => (E.gmarg P θbar' t y - 1 / E.A t) *
        (E.wstar P θbar t - E.wstar P θbar' t)) E.μ :=
      (hg'.sub (integrable_const _)).mul_const _
    have hg1 : Integrable (fun y => E.gmarg P θbar' t y - 1 / E.A t) E.μ :=
      hg'.sub (integrable_const _)
    have hR : Integrable (fun y => E.hstar P θbar' t y + (E.gmarg P θbar' t y - 1 / E.A t) *
        (E.wstar P θbar t - E.wstar P θbar' t)) E.μ := hh'.add hX
    have hmono := integral_mono_ae hh hR hpt
    rw [integral_add hh' hX, integral_mul_const, integral_sub hg' (integrable_const _),
      integral_gmarg_eq, integral_const] at hmono
    simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
    have hθ't : θbar' t = θ' := by simp [θbar']
    rw [hθ't] at hmono
    change E.Vstar P θbar t ≤ E.Vstar P θbar' t + _ at hmono
    linarith
  have hw : ∀ θ' > 0, E.wstar P (Function.update θbar t θ') t = (θ' / E.κ P t) ^ (1 / E.γ) :=
    fun θ' _ => by simp [wstar]
  have hγ : 0 < 1 / E.γ := by have := E.γ_pos; positivity
  have hcont := (E.continuousAt_liq (hθbar t)).const_mul (E.κ P t)
  apply le_antisymm
  · -- thresholds above `θ̄_t`: `κ ℛ(θ̄') ≤ 1/A`
    refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (θbar t)))) ?_
    filter_upwards [self_mem_nhdsWithin] with θ' (hθ' : θbar t < θ')
    have hpos : 0 < θ' := (hθbar t).trans hθ'
    have h := key θ' hpos
    rw [hw θ' hpos, wstar] at h
    have hlt : (θbar t / E.κ P t) ^ (1 / E.γ) < (θ' / E.κ P t) ^ (1 / E.γ) :=
      rpow_lt_rpow (div_pos (hθbar t) hκ).le (div_lt_div_of_pos_right hθ' hκ) hγ
    by_contra hc
    push Not at hc
    have := mul_neg_of_pos_of_neg (sub_pos.2 hc) (sub_neg.2 hlt)
    linarith
  · -- thresholds below `θ̄_t`: `κ ℛ(θ̄') ≥ 1/A`
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (θbar t)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (hθbar t)] with θ' hθ'
    have h := key θ' hθ'.1
    rw [hw θ' hθ'.1, wstar] at h
    have hlt : (θ' / E.κ P t) ^ (1 / E.γ) < (θbar t / E.κ P t) ^ (1 / E.γ) :=
      rpow_lt_rpow (div_pos hθ'.1 hκ).le (div_lt_div_of_pos_right hθ'.2 hκ) hγ
    by_contra hc
    push Not at hc
    have := mul_neg_of_neg_of_pos (sub_neg.2 hc) (sub_pos.2 hlt)
    linarith

/-- Consistency check: under the hypotheses of Lemma 3.1 of the note, the candidate plan is
optimal in the sense of `IsOptimal`. -/
theorem isOptimal_of_lemma_3_1 [IsProbabilityMeasure ℙ] (hS : E.Shocks ℙ θ) (hP : ∀ t, 0 < P t)
    (hθbar : ∀ t, θbar t ∈ Icc E.θL E.θH)
    (h34a : ∀ t, E.A (t + 1) * P t = E.β * E.A t * E.liq (θbar t) * (P (t + 1) + E.D (t + 1)))
    (hlim : Tendsto (fun t => E.β ^ t * E.κ P t * E.wstar P θbar t) atTop (𝓝 0))
    (hsum : Summable fun t => E.β ^ t * E.Vstar P θbar t) (x0 : ℝ) :
    E.IsOptimal ℙ θ P x0 (E.candidate θ P θbar) := by
  obtain ⟨hf, hconv, hle⟩ := lemma_3_1 hS hP hθbar h34a hlim hsum x0
  set U := (P 0 + E.D 0) * x0 / E.A 0 + ∑' t, E.β ^ t * E.Vstar P θbar t
  refine ⟨hf, fun p' hp' ε hε => Eventually.frequently ?_⟩
  have h1 : ∀ᶠ T in atTop, (E.J ℙ θ P x0 p' T : EReal) < ((U + ε / 2 : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt ((hle p' hp').trans_lt (EReal.coe_lt_coe_iff.2 (by linarith)))
  have h2 : ∀ᶠ T in atTop, U - ε / 2 < E.J ℙ θ P x0 (E.candidate θ P θbar) T :=
    hconv.eventually (lt_mem_nhds (by linarith))
  filter_upwards [h1, h2] with T hT1 hT2
  have := EReal.coe_lt_coe_iff.1 hT1
  linarith

end BewleyEconomy

end BubbleNecessity
