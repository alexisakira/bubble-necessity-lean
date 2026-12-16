import BubbleNecessity.Bewley.Necessity

/-!
# Optimality in the Bewley model with preference shocks (Lemma 3.1 of the note)

Deterministic part: CRRA utility, its tangent-line inequality, the per-period bound used in the
proof of Lemma 3.1, and the telescoping identity that rewrites the partial sums of (30) of HT.
-/

open Real Set Filter Topology MeasureTheory

namespace BubbleNecessity

/-- CRRA utility with relative risk aversion `γ`: `log c` if `γ = 1`, else `c^{1-γ}/(1-γ)`. -/
noncomputable def crra (γ c : ℝ) : ℝ := if γ = 1 then log c else c ^ (1 - γ) / (1 - γ)

/-- Admissible consumption: `c ≥ 0`, and `c > 0` when `γ ≥ 1` (where `u(0) = -∞`). -/
def ConsOK (γ c : ℝ) : Prop := 0 ≤ c ∧ (1 ≤ γ → 0 < c)

/-- `(t^p - 1)/p ≤ t - 1` for `p < 1`, `p ≠ 0` (concavity of `t^p/p`). -/
lemma rpow_sub_one_div_le {p t : ℝ} (hp1 : p < 1) (hp0 : p ≠ 0) (ht : 0 ≤ t) (ht0 : p < 0 → 0 < t) :
    (t ^ p - 1) / p ≤ t - 1 := by
  rcases lt_or_gt_of_ne hp0 with hp | hp
  · -- `p < 0`: `t^p = exp(p log t) ≥ 1 + p log t ≥ 1 + p (t - 1)`
    have htp := ht0 hp
    have h1 : 1 + p * log t ≤ t ^ p := by
      rw [rpow_def_of_pos htp, mul_comm]
      linarith [add_one_le_exp (log t * p)]
    have h2 : p * (t - 1) ≤ p * log t :=
      mul_le_mul_of_nonpos_left (log_le_sub_one_of_pos htp) hp.le
    rw [div_le_iff_of_neg hp]
    linarith
  · -- `0 < p < 1`: Bernoulli
    have h := rpow_one_add_le_one_add_mul_self (s := t - 1) (by linarith) hp.le hp1.le
    rw [add_sub_cancel] at h
    rw [div_le_iff₀ hp]
    linarith

/-- Tangent-line inequality for CRRA utility: `u(c) ≤ u(c₀) + u'(c₀)(c - c₀)`. -/
lemma crra_tangent {γ : ℝ} (hγ : 0 < γ) {c c0 : ℝ} (hc0 : 0 < c0) (hc : ConsOK γ c) :
    crra γ c ≤ crra γ c0 + c0 ^ (-γ) * (c - c0) := by
  unfold crra
  split_ifs with h1
  · have hc' := hc.2 h1.ge
    subst h1
    rw [rpow_neg_one, ← div_eq_inv_mul]
    have := log_le_sub_one_of_pos (div_pos hc' hc0)
    rw [log_div hc'.ne' hc0.ne'] at this
    have h : c / c0 - 1 = (c - c0) / c0 := by field_simp
    linarith
  · set p := 1 - γ with hp
    have hp1 : p < 1 := by linarith
    have hp0 : p ≠ 0 := fun h => h1 (by linarith)
    set t := c / c0 with ht
    have ht0 : 0 ≤ t := div_nonneg hc.1 hc0.le
    have hct : c = c0 * t := by rw [ht]; field_simp
    have htpos : p < 0 → 0 < t := fun hp' => div_pos (hc.2 (by linarith)) hc0
    have key := rpow_sub_one_div_le hp1 hp0 ht0 htpos
    have hcp : c ^ p = c0 ^ p * t ^ p := by rw [hct, mul_rpow hc0.le ht0]
    have hc0p : c0 ^ (-γ) * (c - c0) = c0 ^ p * (t - 1) := by
      rw [hct, show c0 * t - c0 = c0 * (t - 1) by ring, ← mul_assoc, ← rpow_add_one hc0.ne',
        show -γ + 1 = p by rw [hp]; ring]
    rw [hcp, hc0p]
    have hpos : 0 < c0 ^ p := rpow_pos_of_pos hc0 p
    have : c0 ^ p * t ^ p / p = c0 ^ p / p + c0 ^ p * ((t ^ p - 1) / p) := by
      field_simp
      ring
    rw [this]
    have := mul_le_mul_of_nonneg_left key hpos.le
    linarith

/-- `((x)^{1/γ})^{-γ} = 1/x`. -/
lemma rpow_inv_rpow_neg {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) : (x ^ (1 / γ)) ^ (-γ) = x⁻¹ := by
  rw [← rpow_mul hx.le, show 1 / γ * -γ = -1 by field_simp, rpow_neg_one]

/-- **Per-period bound** in the proof of Lemma 3.1. With `w* = (θ̄/κ)^{1/γ}`,
`c*(θ) = min{(θ/κ)^{1/γ}, w*}` and `g(θ) = max{θ (w*)^{-γ}, κ}`, any admissible `c ≤ w` has
`θ u(c) + κ (w - c) ≤ θ u(c*) + κ (w* - c*) + g(θ) (w - w*)`. -/
lemma period_le {γ κ θ θbar w c : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hθ : 0 < θ) (hθbar : 0 < θbar)
    (hcw : c ≤ w) (hc : ConsOK γ c) :
    θ * crra γ c + κ * (w - c) ≤
      θ * crra γ (min ((θ / κ) ^ (1 / γ)) ((θbar / κ) ^ (1 / γ))) +
        κ * ((θbar / κ) ^ (1 / γ) - min ((θ / κ) ^ (1 / γ)) ((θbar / κ) ^ (1 / γ))) +
        max (θ * ((θbar / κ) ^ (1 / γ)) ^ (-γ)) κ * (w - (θbar / κ) ^ (1 / γ)) := by
  set ws := (θbar / κ) ^ (1 / γ) with hws
  have hws0 : 0 < ws := rpow_pos_of_pos (div_pos hθbar hκ) _
  have hwsγ : θ * ws ^ (-γ) = θ * κ / θbar := by
    rw [hws, rpow_inv_rpow_neg hγ (div_pos hθbar hκ), inv_div]; ring
  rcases le_or_gt θ θbar with h | h
  · -- `θ ≤ θ̄`: `c* = (θ/κ)^{1/γ}` and `g = κ`
    have hle : (θ / κ) ^ (1 / γ) ≤ ws :=
      rpow_le_rpow (div_pos hθ hκ).le (div_le_div_of_nonneg_right h hκ.le) (by positivity)
    rw [min_eq_left hle]
    set cs := (θ / κ) ^ (1 / γ) with hcs
    have hcs0 : 0 < cs := rpow_pos_of_pos (div_pos hθ hκ) _
    have hmax : max (θ * ws ^ (-γ)) κ = κ :=
      max_eq_right (by rw [hwsγ, div_le_iff₀ hθbar]; nlinarith)
    rw [hmax]
    have ht := crra_tangent hγ hcs0 hc
    have hu : θ * cs ^ (-γ) = κ := by
      rw [hcs, rpow_inv_rpow_neg hγ (div_pos hθ hκ), inv_div]; field_simp
    have hexp : θ * (crra γ cs + cs ^ (-γ) * (c - cs)) = θ * crra γ cs + κ * (c - cs) := by
      rw [mul_add, ← mul_assoc, hu]
    have := mul_le_mul_of_nonneg_left ht hθ.le
    linarith
  · -- `θ > θ̄`: `c* = w*` and `g = θ κ / θ̄ > κ`
    have hle : ws ≤ (θ / κ) ^ (1 / γ) :=
      rpow_le_rpow (div_pos hθbar hκ).le (div_le_div_of_nonneg_right h.le hκ.le) (by positivity)
    rw [min_eq_right hle, sub_self, mul_zero, add_zero]
    have hg : κ ≤ θ * ws ^ (-γ) := by
      rw [hwsγ, le_div_iff₀ hθbar]; nlinarith
    rw [max_eq_left hg]
    have ht := crra_tangent hγ hws0 hc
    have hexp : θ * (crra γ ws + ws ^ (-γ) * (c - ws)) =
        θ * crra γ ws + θ * ws ^ (-γ) * (c - ws) := by ring
    have := mul_le_mul_of_nonneg_left ht hθ.le
    have := mul_le_mul_of_nonneg_right hg (by linarith : (0 : ℝ) ≤ w - c)
    have : θ * ws ^ (-γ) * (c - ws) + θ * ws ^ (-γ) * (w - c) = θ * ws ^ (-γ) * (w - ws) := by
      ring
    linarith

/-- **Telescoping identity** in the proof of Lemma 3.1. Given prices `P_t > 0`, let
`κ_t = β (P_{t+1} + D_{t+1}) / (P_t A_{t+1})`. If `w_t = A_t ℓ_t + (P_t + D_t) x_{t-1}`
(with `x_{-1} = x₀`) and `c_t + P_t x_t = w_t`, then
`∑_{t≤T} β^t (a_t - ℓ_t) = (P_0 + D_0) x₀ / A_0 - β^T κ_T P_T x_T
  + ∑_{t≤T} β^t (a_t + κ_t (w_t - c_t) - w_t / A_t)`. -/
lemma telescope {β : ℝ} {A P D a ℓ c x w : ℕ → ℝ} {x0 : ℝ} (hA : ∀ t, 0 < A t)
    (hP : ∀ t, 0 < P t)
    (hw : ∀ t, w t = A t * ℓ t + (P t + D t) * (if t = 0 then x0 else x (t - 1)))
    (hb : ∀ t, c t + P t * x t = w t) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), β ^ t * (a t - ℓ t) =
      (P 0 + D 0) * x0 / A 0 -
        β ^ T * (β * (P (T + 1) + D (T + 1)) / (P T * A (T + 1))) * P T * x T +
        ∑ t ∈ Finset.range (T + 1), β ^ t * (a t +
          β * (P (t + 1) + D (t + 1)) / (P t * A (t + 1)) * (w t - c t) - w t / A t) := by
  have hℓ : ∀ t, ℓ t = (w t - (P t + D t) * (if t = 0 then x0 else x (t - 1))) / A t :=
    fun t => by rw [hw t]; field_simp [(hA t).ne']; ring
  have hwc : ∀ t, w t - c t = P t * x t := fun t => by rw [← hb t]; ring
  induction T with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
    rw [hℓ 0, hwc 0]
    simp only [↓reduceIte]
    have := hA 0; have := hP 0; have := hA 1
    field_simp
    ring
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [hℓ (T + 1), hwc (T + 1)]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have := hA (T + 1); have := hP T; have := hP (T + 1); have := hA (T + 2)
    field_simp
    ring

/-! ## Continuity of CRRA utility -/

lemma continuousOn_crra (γ : ℝ) : ContinuousOn (crra γ) (Ioi 0) := by
  unfold crra
  by_cases h : γ = 1
  · simp only [h, if_true]
    exact continuousOn_log.mono fun x hx => by simp [ne_of_gt (mem_Ioi.1 hx)]
  · simp only [h, if_false]
    exact (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (mem_Ioi.1 hx))).div_const _

lemma measurable_crra (γ : ℝ) : Measurable (crra γ) := by
  unfold crra
  by_cases h : γ = 1
  · simp only [h, if_true]; exact measurable_log
  · simp only [h, if_false]; exact (measurable_id.pow_const _).div_const _

namespace BewleyEconomy

variable (E : BewleyEconomy)

/-! ## The candidate plan of Lemma 3.1 of the note -/

/-- `κ_t = β R_t / A_{t+1} = β (P_{t+1} + D_{t+1}) / (P_t A_{t+1})`. -/
noncomputable def κ (P : ℕ → ℝ) (t : ℕ) : ℝ := E.β * (P (t + 1) + E.D (t + 1)) / (P t * E.A (t + 1))

/-- Target wealth `w*_t = (θ̄_t / κ_t)^{1/γ}`. -/
noncomputable def wstar (P θbar : ℕ → ℝ) (t : ℕ) : ℝ := (θbar t / E.κ P t) ^ (1 / E.γ)

/-- Candidate consumption `c*_t(θ) = min{(θ / κ_t)^{1/γ}, w*_t}`. -/
noncomputable def cstar (P θbar : ℕ → ℝ) (t : ℕ) (θ : ℝ) : ℝ :=
  min ((θ / E.κ P t) ^ (1 / E.γ)) (E.wstar P θbar t)

/-- The period-`t` payoff of the candidate, `θ u(c*) + κ_t (w* - c*) - w*/A_t`. -/
noncomputable def hstar (P θbar : ℕ → ℝ) (t : ℕ) (θ : ℝ) : ℝ :=
  θ * crra E.γ (E.cstar P θbar t θ) + E.κ P t * (E.wstar P θbar t - E.cstar P θbar t θ) -
    E.wstar P θbar t / E.A t

/-- `V*_t = E[θ u(c*_t(θ)) + κ_t (w*_t - c*_t(θ))] - w*_t / A_t`. -/
noncomputable def Vstar (P θbar : ℕ → ℝ) (t : ℕ) : ℝ := ∫ θ, E.hstar P θbar t θ ∂E.μ

/-- `g_t(θ) = κ_t max{1, θ / θ̄_t}`, the marginal value of wealth when the shock is `θ`. -/
noncomputable def gmarg (P θbar : ℕ → ℝ) (t : ℕ) (θ : ℝ) : ℝ := E.κ P t * max 1 (θ / θbar t)

/-! ## Agents' plans -/

/-- A plan of an agent. Wealth `w_t = W_t(θ_0, …, θ_{t-1})` is chosen (through labor) before
`θ_t` realizes; consumption `c_t` and asset holdings `x_t` are chosen after. -/
structure Plan (Ω : Type*) where
  W : (t : ℕ) → (Finset.range t → ℝ) → ℝ
  c : ℕ → Ω → ℝ
  x : ℕ → Ω → ℝ

variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (θ : ℕ → Ω → ℝ)

namespace Plan

variable {E ℙ θ}
variable (p : Plan Ω)

/-- Wealth `w_t`. -/
def w (θ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ := p.W t fun i => θ i ω

/-- Labor `ℓ_t = (w_t - (P_t + D_t) x_{t-1}) / A_t` from the budget constraint (31) of HT, with
initial holdings `x_{-1} = x₀`. -/
noncomputable def ℓ (E : BewleyEconomy) (P : ℕ → ℝ) (x0 : ℝ) (θ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ℝ :=
  (p.w θ t ω - (P t + E.D t) * (if t = 0 then x0 else p.x (t - 1) ω)) / E.A t

end Plan

/-- Feasible plans: `w_t` depends measurably on past shocks; `c_t ≥ 0` (`> 0` if `γ ≥ 1`),
no short sales `x_t ≥ 0`, and the budget `c_t + P_t x_t = w_t`. We also ask the integrability
needed for expected utility to be defined. -/
def Feasible (P : ℕ → ℝ) (p : Plan Ω) : Prop :=
  ∀ t, Measurable (p.W t) ∧
    (∀ᵐ ω ∂ℙ, ConsOK E.γ (p.c t ω) ∧ 0 ≤ p.x t ω ∧ p.c t ω + P t * p.x t ω = p.w θ t ω) ∧
    Integrable (p.w θ t) ℙ ∧ Integrable (p.c t) ℙ ∧
    Integrable (fun ω => θ t ω * crra E.γ (p.c t ω)) ℙ ∧ Integrable (p.x t) ℙ

/-- Expected utility up to date `T`: `E ∑_{t ≤ T} β^t (θ_t u(c_t) - ℓ_t)`, the partial sums
of (30) of HT. -/
noncomputable def J (P : ℕ → ℝ) (x0 : ℝ) (p : Plan Ω) (T : ℕ) : ℝ :=
  ∫ ω, ∑ t ∈ Finset.range (T + 1), E.β ^ t * (θ t ω * crra E.γ (p.c t ω) - p.ℓ E P x0 θ t ω) ∂ℙ

/-- The candidate plan of Lemma 3.1 of the note. -/
noncomputable def candidate (P θbar : ℕ → ℝ) : Plan Ω where
  W t _ := E.wstar P θbar t
  c t ω := E.cstar P θbar t (θ t ω)
  x t ω := (E.wstar P θbar t - E.cstar P θbar t (θ t ω)) / P t

/-- Shocks: i.i.d. with law `F`. -/
structure Shocks : Prop where
  meas : ∀ t, Measurable (θ t)
  indep : ProbabilityTheory.iIndepFun θ ℙ
  law : ∀ t, ℙ.map (θ t) = E.μ

/-! ## Proof of Lemma 3.1 of the note -/

section Proof

variable {E ℙ θ} [IsProbabilityMeasure ℙ]

lemma Shocks.ae_mem (hS : E.Shocks ℙ θ) (t : ℕ) : ∀ᵐ ω ∂ℙ, θ t ω ∈ Icc E.θL E.θH :=
  ae_of_ae_map (hS.meas t).aemeasurable (by rw [hS.law t]; exact E.ae_mem)

/-- A function continuous on `[θ_L, θ_H]`, evaluated at `θ_t`, is integrable, with
expectation `∫ f dF`. -/
lemma Shocks.integrable_comp (hS : E.Shocks ℙ θ) (t : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc E.θL E.θH)) :
    Integrable (fun ω => f (θ t ω)) ℙ ∧ ∫ ω, f (θ t ω) ∂ℙ = ∫ y, f y ∂E.μ := by
  have hμ : Integrable f E.μ := by
    have h := hf.integrableOn_compact (μ := E.μ) isCompact_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem E.ae_mem] at h
  have hm : AEStronglyMeasurable f (ℙ.map (θ t)) := by rw [hS.law t]; exact hμ.1
  refine ⟨(integrable_map_measure hm (hS.meas t).aemeasurable).1 (by rw [hS.law t]; exact hμ), ?_⟩
  rw [← integral_map (hS.meas t).aemeasurable hm, hS.law t]

variable {P θbar : ℕ → ℝ}

lemma θbar_pos (hθbar : ∀ t, θbar t ∈ Icc E.θL E.θH) (t : ℕ) : 0 < θbar t :=
  lt_of_lt_of_le E.θL_pos (hθbar t).1

lemma κ_pos (hP : ∀ t, 0 < P t) (t : ℕ) : 0 < E.κ P t :=
  div_pos (mul_pos E.β_pos (add_pos_of_pos_of_nonneg (hP _) (E.D_nonneg _)))
    (mul_pos (hP t) (E.A_pos _))

lemma wstar_pos (hP : ∀ t, 0 < P t) (hθbar : ∀ t, θbar t ∈ Icc E.θL E.θH) (t : ℕ) :
    0 < E.wstar P θbar t :=
  rpow_pos_of_pos (div_pos (θbar_pos hθbar t) (κ_pos (E := E) hP t)) _

lemma continuous_cstar (t : ℕ) : Continuous (E.cstar P θbar t) :=
  ((continuous_id.div_const _).rpow_const fun _ => Or.inr (by have := E.γ_pos; positivity)).min
    continuous_const

lemma cstar_pos (hP : ∀ t, 0 < P t) (hθbar : ∀ t, θbar t ∈ Icc E.θL E.θH) (t : ℕ) {y : ℝ}
    (hy : y ∈ Icc E.θL E.θH) : 0 < E.cstar P θbar t y :=
  lt_min (rpow_pos_of_pos (div_pos (lt_of_lt_of_le E.θL_pos hy.1) (κ_pos (E := E) hP t)) _)
    (wstar_pos hP hθbar t)

lemma cstar_le (t : ℕ) (y : ℝ) : E.cstar P θbar t y ≤ E.wstar P θbar t := min_le_right _ _

lemma continuousOn_hstar (hP : ∀ t, 0 < P t) (hθbar : ∀ t, θbar t ∈ Icc E.θL E.θH) (t : ℕ) :
    ContinuousOn (E.hstar P θbar t) (Icc E.θL E.θH) := by
  have hc := (continuous_cstar (E := E) (P := P) (θbar := θbar) t).continuousOn
    (s := Icc E.θL E.θH)
  have hu : ContinuousOn (fun y => crra E.γ (E.cstar P θbar t y)) (Icc E.θL E.θH) :=
    (continuousOn_crra E.γ).comp hc fun y hy => cstar_pos hP hθbar t hy
  exact ((continuousOn_id.mul hu).add (continuousOn_const.mul (continuousOn_const.sub hc))).sub
    continuousOn_const

lemma continuous_gmarg (t : ℕ) : Continuous (E.gmarg P θbar t) :=
  continuous_const.mul (continuous_const.max (continuous_id.div_const _))

/-- (34a) of HT says `κ_t ℛ(θ̄_t) = 1 / A_t`. -/
lemma κ_mul_liq (hP : ∀ t, 0 < P t)
    (h34a : ∀ t, E.A (t + 1) * P t = E.β * E.A t * E.liq (θbar t) * (P (t + 1) + E.D (t + 1)))
    (t : ℕ) : E.κ P t * E.liq (θbar t) = 1 / E.A t := by
  have := E.A_pos t; have := E.A_pos (t + 1); have := hP t
  unfold κ
  field_simp
  linear_combination -(h34a t)

/-- `E[g_t(θ)] = 1 / A_t`: the first-order condition for `w` at `w*_t`. -/
lemma integral_gmarg (hP : ∀ t, 0 < P t)
    (h34a : ∀ t, E.A (t + 1) * P t = E.β * E.A t * E.liq (θbar t) * (P (t + 1) + E.D (t + 1)))
    (t : ℕ) : ∫ y, E.gmarg P θbar t y ∂E.μ = 1 / E.A t := by
  rw [← κ_mul_liq hP h34a t, liq, ← integral_const_mul]
  rfl

/-- Pointwise bound: the period payoff of any admissible choice is at most the candidate's plus
`(g_t(θ) - 1/A_t)(w - w*_t)`. -/
lemma bracket_le (hP : ∀ t, 0 < P t) (hθbar : ∀ t, θbar t ∈ Icc E.θL E.θH) (t : ℕ) {y w c : ℝ}
    (hy : y ∈ Icc E.θL E.θH) (hcw : c ≤ w) (hc : ConsOK E.γ c) :
    y * crra E.γ c + E.κ P t * (w - c) - w / E.A t ≤
      E.hstar P θbar t y + (E.gmarg P θbar t y - 1 / E.A t) * (w - E.wstar P θbar t) := by
  have hκ := κ_pos (E := E) hP t
  have hθb := θbar_pos hθbar t
  have hy0 : 0 < y := lt_of_lt_of_le E.θL_pos hy.1
  have h := period_le E.γ_pos hκ hy0 hθb hcw hc
  have hg : max (y * ((θbar t / E.κ P t) ^ (1 / E.γ)) ^ (-E.γ)) (E.κ P t) = E.gmarg P θbar t y := by
    rw [rpow_inv_rpow_neg E.γ_pos (div_pos hθb hκ), inv_div, gmarg,
      show y * (E.κ P t / θbar t) = E.κ P t * (y / θbar t) by ring,
      max_comm, mul_max_of_nonneg _ _ hκ.le, mul_one]
  rw [hg] at h
  unfold hstar
  unfold cstar wstar
  linear_combination h

variable (hS : E.Shocks ℙ θ) {x0 : ℝ}
include hS

/-- The period-`t` payoff `θ_t u(c_t) + κ_t (w_t - c_t) - w_t / A_t` of a plan. -/
noncomputable def bracket (P : ℕ → ℝ) (p : Plan Ω) (t : ℕ) (ω : Ω) : ℝ :=
  θ t ω * crra E.γ (p.c t ω) + E.κ P t * (p.w θ t ω - p.c t ω) - p.w θ t ω / E.A t

omit hS [IsProbabilityMeasure ℙ] in
lemma integrable_bracket {p : Plan Ω} (hp : E.Feasible ℙ θ P p) (t : ℕ) :
    Integrable (bracket (E := E) (θ := θ) P p t) ℙ :=
  ((hp t).2.2.2.2.1.add (((hp t).2.2.1.sub (hp t).2.2.2.1).const_mul _)).sub
    ((hp t).2.2.1.div_const _)

omit hS in
/-- Expected utility, rewritten with the telescoping identity. -/
lemma J_eq (hP : ∀ t, 0 < P t) {p : Plan Ω} (hp : E.Feasible ℙ θ P p) (T : ℕ) :
    E.J ℙ θ P x0 p T = (P 0 + E.D 0) * x0 / E.A 0 -
      E.β ^ T * E.κ P T * P T * ∫ ω, p.x T ω ∂ℙ +
      ∑ t ∈ Finset.range (T + 1), E.β ^ t * ∫ ω, bracket (E := E) (θ := θ) P p t ω ∂ℙ := by
  have hae : ∀ᵐ ω ∂ℙ, ∑ t ∈ Finset.range (T + 1),
      E.β ^ t * (θ t ω * crra E.γ (p.c t ω) - p.ℓ E P x0 θ t ω) =
      (P 0 + E.D 0) * x0 / E.A 0 - E.β ^ T * E.κ P T * P T * p.x T ω +
      ∑ t ∈ Finset.range (T + 1), E.β ^ t * bracket (E := E) (θ := θ) P p t ω := by
    filter_upwards [ae_all_iff.2 fun t => (hp t).2.1] with ω hω
    exact telescope (a := fun t => θ t ω * crra E.γ (p.c t ω)) (ℓ := fun t => p.ℓ E P x0 θ t ω)
      (c := fun t => p.c t ω) (x := fun t => p.x t ω) (w := fun t => p.w θ t ω) E.A_pos hP
      (fun t => by simp only [Plan.ℓ]; field_simp [(E.A_pos t).ne']; ring)
      (fun t => (hω t).2.2) T
  rw [J, integral_congr_ae hae, integral_add, integral_sub, integral_const, integral_const_mul,
    integral_finsetSum]
  · simp only [probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  · exact fun t _ => (integrable_bracket hp t).const_mul _
  · exact integrable_const _
  · exact (hp T).2.2.2.2.2.const_mul _
  · exact (integrable_const _).sub ((hp T).2.2.2.2.2.const_mul _)
  · exact integrable_finset_sum _ fun t _ => (integrable_bracket hp t).const_mul _

/-- The key inequality: `E[θ_t u(c_t) + κ_t (w_t - c_t) - w_t / A_t] ≤ V*_t` for every
feasible plan. -/
lemma integral_bracket_le (hP : ∀ t, 0 < P t) (hθbar : ∀ t, θbar t ∈ Icc E.θL E.θH)
    (h34a : ∀ t, E.A (t + 1) * P t = E.β * E.A t * E.liq (θbar t) * (P (t + 1) + E.D (t + 1)))
    {p : Plan Ω} (hp : E.Feasible ℙ θ P p) (t : ℕ) :
    ∫ ω, bracket (E := E) (θ := θ) P p t ω ∂ℙ ≤ E.Vstar P θbar t := by
  have hh := hS.integrable_comp t (continuousOn_hstar hP hθbar t)
  have hg := hS.integrable_comp t (continuous_gmarg (E := E) (P := P) (θbar := θbar) t).continuousOn
  have hind : ProbabilityTheory.IndepFun (fun ω => E.gmarg P θbar t (θ t ω) - 1 / E.A t)
      (fun ω => p.w θ t ω - E.wstar P θbar t) ℙ := by
    have hφ : Measurable (fun v : ({t} : Finset ℕ) → ℝ => v ⟨t, Finset.mem_singleton_self t⟩) :=
      measurable_pi_apply _
    have h0 := hS.indep.indepFun_finset {t} (Finset.range t)
      (Finset.disjoint_singleton_left.2 (by simp)) hS.meas
    exact h0.comp (φ := fun v => E.gmarg P θbar t (v ⟨t, Finset.mem_singleton_self t⟩) - 1 / E.A t)
      (ψ := fun v => p.W t v - E.wstar P θbar t)
      (((continuous_gmarg t).measurable.comp hφ).sub_const _)
      ((hp t).1.sub_const _)
  have hX : Integrable (fun ω => E.gmarg P θbar t (θ t ω) - 1 / E.A t) ℙ :=
    hg.1.sub (integrable_const _)
  have hY : Integrable (fun ω => p.w θ t ω - E.wstar P θbar t) ℙ :=
    (hp t).2.2.1.sub (integrable_const _)
  have hXY : Integrable (fun ω => (E.gmarg P θbar t (θ t ω) - 1 / E.A t) *
      (p.w θ t ω - E.wstar P θbar t)) ℙ := hind.integrable_mul hX hY
  have hbound : ∀ᵐ ω ∂ℙ, bracket (E := E) (θ := θ) P p t ω ≤
      E.hstar P θbar t (θ t ω) + (E.gmarg P θbar t (θ t ω) - 1 / E.A t) *
        (p.w θ t ω - E.wstar P θbar t) := by
    filter_upwards [hS.ae_mem t, (hp t).2.1] with ω hy ⟨hc, hx, hb⟩
    have hcw : p.c t ω ≤ p.w θ t ω := by rw [← hb]; nlinarith [hP t]
    exact bracket_le hP hθbar t hy hcw hc
  have hprod : ∫ ω, (E.gmarg P θbar t (θ t ω) - 1 / E.A t) * (p.w θ t ω - E.wstar P θbar t) ∂ℙ =
      (∫ ω, (E.gmarg P θbar t (θ t ω) - 1 / E.A t) ∂ℙ) * ∫ ω, (p.w θ t ω - E.wstar P θbar t) ∂ℙ :=
    hind.integral_fun_mul_eq_mul_integral hX.1 hY.1
  calc ∫ ω, bracket (E := E) (θ := θ) P p t ω ∂ℙ
      ≤ ∫ ω, (E.hstar P θbar t (θ t ω) + (E.gmarg P θbar t (θ t ω) - 1 / E.A t) *
          (p.w θ t ω - E.wstar P θbar t)) ∂ℙ :=
        integral_mono_ae (integrable_bracket hp t) (hh.1.add hXY) hbound
    _ = E.Vstar P θbar t := by
        rw [integral_add hh.1 hXY, hh.2, hprod, integral_sub hg.1 (integrable_const _), hg.2,
          integral_gmarg hP h34a, integral_const]
        simp [Vstar]

omit hS in
lemma Feasible.integral_x_nonneg {p : Plan Ω} (hp : E.Feasible ℙ θ P p) (T : ℕ) :
    0 ≤ ∫ ω, p.x T ω ∂ℙ :=
  integral_nonneg_of_ae (by filter_upwards [(hp T).2.1] with ω h using h.2.1)

/-- The candidate plan is feasible. -/
lemma candidate_feasible (hP : ∀ t, 0 < P t) (hθbar : ∀ t, θbar t ∈ Icc E.θL E.θH) :
    E.Feasible ℙ θ P (E.candidate θ P θbar) := by
  intro t
  have hc := (continuous_cstar (E := E) (P := P) (θbar := θbar) t).continuousOn
    (s := Icc E.θL E.θH)
  refine ⟨measurable_const, ?_, integrable_const _, (hS.integrable_comp t hc).1, ?_, ?_⟩
  · filter_upwards [hS.ae_mem t] with ω hy
    have h0 := cstar_pos hP hθbar t hy
    refine ⟨⟨h0.le, fun _ => h0⟩, div_nonneg (sub_nonneg.2 (cstar_le t _)) (hP t).le, ?_⟩
    simp only [candidate, Plan.w]
    field_simp [(hP t).ne']
    ring
  · have hu : ContinuousOn (fun y => crra E.γ (E.cstar P θbar t y)) (Icc E.θL E.θH) :=
      (continuousOn_crra E.γ).comp hc fun y hy => cstar_pos hP hθbar t hy
    exact (hS.integrable_comp t (continuousOn_id.mul hu)).1
  · exact (hS.integrable_comp t ((continuousOn_const.sub hc).div_const (P t))).1

/-- **Lemma 3.1 of the note** (sufficiency of the conditions of Proposition 4 of HT). Suppose
(34a) of HT holds, `β^t κ_t w*_t → 0`, and `∑ β^t V*_t` converges. Then the candidate plan is
feasible, its expected utility converges to `U* = (P_0 + D_0) x₀ / A_0 + ∑ β^t V*_t`, and every
feasible plan has `limsup_T E ∑_{t ≤ T} β^t (θ_t u(c_t) - ℓ_t) ≤ U*`. -/
theorem lemma_3_1 (hP : ∀ t, 0 < P t) (hθbar : ∀ t, θbar t ∈ Icc E.θL E.θH)
    (h34a : ∀ t, E.A (t + 1) * P t = E.β * E.A t * E.liq (θbar t) * (P (t + 1) + E.D (t + 1)))
    (hlim : Tendsto (fun t => E.β ^ t * E.κ P t * E.wstar P θbar t) atTop (𝓝 0))
    (hsum : Summable fun t => E.β ^ t * E.Vstar P θbar t) (x0 : ℝ) :
    E.Feasible ℙ θ P (E.candidate θ P θbar) ∧
      Tendsto (E.J ℙ θ P x0 (E.candidate θ P θbar)) atTop
        (𝓝 ((P 0 + E.D 0) * x0 / E.A 0 + ∑' t, E.β ^ t * E.Vstar P θbar t)) ∧
      ∀ p, E.Feasible ℙ θ P p →
        limsup (fun T => (E.J ℙ θ P x0 p T : EReal)) atTop ≤
          (((P 0 + E.D 0) * x0 / E.A 0 + ∑' t, E.β ^ t * E.Vstar P θbar t : ℝ) : EReal) := by
  set C := (P 0 + E.D 0) * x0 / E.A 0
  set S : ℕ → ℝ := fun T => ∑ t ∈ Finset.range (T + 1), E.β ^ t * E.Vstar P θbar t
  have hS_lim : Tendsto S atTop (𝓝 (∑' t, E.β ^ t * E.Vstar P θbar t)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hcand := candidate_feasible hS hP hθbar
  -- the candidate attains `V*_t` in each period
  have hVc : ∀ t, ∫ ω, bracket (E := E) (θ := θ) P (E.candidate θ P θbar) t ω ∂ℙ =
      E.Vstar P θbar t := fun t => (hS.integrable_comp t (continuousOn_hstar hP hθbar t)).2
  refine ⟨hcand, ?_, fun p hp => ?_⟩
  · -- the boundary term vanishes
    set e : ℕ → ℝ := fun T => E.β ^ T * E.κ P T * P T *
      ∫ ω, (E.candidate θ P θbar).x T ω ∂ℙ
    have he : ∀ T, 0 ≤ e T ∧ e T ≤ E.β ^ T * E.κ P T * E.wstar P θbar T := by
      intro T
      have hk : 0 ≤ E.β ^ T * E.κ P T * P T :=
        mul_nonneg (mul_nonneg (pow_nonneg E.β_pos.le _) (κ_pos (E := E) hP T).le) (hP T).le
      have hle : ∫ ω, (E.candidate θ P θbar).x T ω ∂ℙ ≤ E.wstar P θbar T / P T := by
        have := integral_mono_ae (hcand T).2.2.2.2.2 (integrable_const (E.wstar P θbar T / P T))
          (by
            filter_upwards [hS.ae_mem T] with ω hy
            exact div_le_div_of_nonneg_right
              (by linarith [cstar_pos hP hθbar T hy]) (hP T).le)
        simpa using this
      refine ⟨mul_nonneg hk (Feasible.integral_x_nonneg hcand T), ?_⟩
      calc e T ≤ E.β ^ T * E.κ P T * P T * (E.wstar P θbar T / P T) :=
            mul_le_mul_of_nonneg_left hle hk
        _ = E.β ^ T * E.κ P T * E.wstar P θbar T := by field_simp [(hP T).ne']
    have he0 : Tendsto e atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun T => (he T).1) fun T => (he T).2
    have hJ : E.J ℙ θ P x0 (E.candidate θ P θbar) = fun T => C - e T + S T := by
      funext T
      rw [J_eq hP hcand]
      simp only [hVc, e, S, C]
    rw [hJ]
    simpa using (tendsto_const_nhds.sub he0).add hS_lim
  · have hJ : ∀ T, E.J ℙ θ P x0 p T ≤ C + S T := by
      intro T
      rw [J_eq hP hp]
      have h1 : 0 ≤ E.β ^ T * E.κ P T * P T * ∫ ω, p.x T ω ∂ℙ :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg E.β_pos.le _) (κ_pos (E := E) hP T).le)
          (hP T).le) (Feasible.integral_x_nonneg hp T)
      have h2 : ∑ t ∈ Finset.range (T + 1), E.β ^ t * ∫ ω, bracket (E := E) (θ := θ) P p t ω ∂ℙ ≤
          S T := Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (integral_bracket_le hS hP hθbar h34a hp t)
          (pow_nonneg E.β_pos.le _)
      linarith
    calc limsup (fun T => (E.J ℙ θ P x0 p T : EReal)) atTop
        ≤ limsup (fun T => ((C + S T : ℝ) : EReal)) atTop :=
          limsup_le_limsup (Eventually.of_forall fun T => EReal.coe_le_coe_iff.2 (hJ T))
      _ = ((C + ∑' t, E.β ^ t * E.Vstar P θbar t : ℝ) : EReal) :=
          (EReal.tendsto_coe.2 (tendsto_const_nhds.add hS_lim)).limsup_eq

end Proof

end BewleyEconomy

end BubbleNecessity
