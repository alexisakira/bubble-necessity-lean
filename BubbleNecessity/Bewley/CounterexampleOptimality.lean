import BubbleNecessity.Bewley.Optimality
import BubbleNecessity.Bewley.Counterexample

/-!
# The counterexample is an equilibrium with optimizing agents

Lemma 3.1 of the note applies to the equilibrium path of Proposition 3.2 of the note: we check
`β^t κ_t w*_t → 0` (here `κ_t w*_t = θ̄_t ≤ 2`) and that `∑ β^t V*_t` converges (here
`|V*_t| ≤ 70 + 2t`). We also build a probability space carrying i.i.d. shocks with any given
law (`BewleyEconomy.shocks_infinitePi`), so the optimality statement is not vacuous.
-/

open Real Set Filter Topology MeasureTheory

namespace BubbleNecessity

namespace BewleyEconomy

/-- The canonical shock space: `Ω = ℕ → ℝ` with the product measure `F^ℕ` and `θ_t(ω) = ω_t`. -/
lemma shocks_infinitePi (E : BewleyEconomy) :
    E.Shocks (Measure.infinitePi fun _ : ℕ => E.μ) fun t ω => ω t where
  meas t := measurable_pi_apply t
  indep := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => E.μ) (X := fun _ => id)
    fun _ => measurable_id
  law t := Measure.infinitePi_map_eval _ t

end BewleyEconomy

open BewleyEconomy

lemma cex_h34a (t : ℕ) : cex.A (t + 1) * cexP t =
    cex.β * cex.A t * cex.liq (cexθ t) * (cexP (t + 1) + cex.D (t + 1)) :=
  (cex_isEquilibriumPath t).2.2

lemma cexθ_mem (t : ℕ) : cexθ t ∈ Icc cex.θL cex.θH := (cex_isEquilibriumPath t).1

lemma cex_liq_bounds (t : ℕ) : 1 ≤ cex.liq (cexθ t) ∧ cex.liq (cexθ t) ≤ 3 / 2 := by
  have hx0 := cexX_nonneg t (cexP_mem (t + 1)).1
  have hx1 := cexX_le_one t (cexP_mem (t + 1)).2
  rw [cexθ, cex_liq hx0 hx1]
  have h1 : 1 / 2 ≤ 1 / (1 + cexX t (cexP (t + 1))) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : 1 / (1 + cexX t (cexP (t + 1))) ≤ 1 / 1 :=
    one_div_le_one_div_of_le one_pos (by linarith)
  constructor <;> linarith

lemma cex_γ_inv : 1 / cex.γ = 1 := by simp

lemma cex_κ_pos (t : ℕ) : 0 < cex.κ cexP t := κ_pos (E := cex) cexP_pos t

/-- `1 / κ_t = A_t ℛ(θ̄_t)`. -/
lemma cex_inv_κ (t : ℕ) : 1 / cex.κ cexP t = cex.A t * cex.liq (cexθ t) := by
  have h := κ_mul_liq (E := cex) (θbar := cexθ) cexP_pos cex_h34a t
  have hκ := cex_κ_pos t
  have hA := cex.A_pos t
  field_simp at h ⊢
  linarith

lemma cex_wstar (t : ℕ) : cex.wstar cexP cexθ t = cexθ t / cex.κ cexP t := by
  rw [wstar, cex_γ_inv, rpow_one]

lemma cex_cstar (t : ℕ) (y : ℝ) :
    cex.cstar cexP cexθ t y = min (y / cex.κ cexP t) (cexθ t / cex.κ cexP t) := by
  rw [cstar, cex_wstar, cex_γ_inv, rpow_one]

/-- `|h*_t(θ)| ≤ 70 + 2t` on `[1, 2]`. -/
lemma cex_hstar_bound (t : ℕ) {y : ℝ} (hy : y ∈ Icc (1 : ℝ) 2) :
    |cex.hstar cexP cexθ t y| ≤ 70 + 2 * t := by
  set κ := cex.κ cexP t with hκdef
  set L := cex.liq (cexθ t)
  set θb := cexθ t
  have hκ : 0 < κ := cex_κ_pos t
  have hL := cex_liq_bounds t
  have hθb : θb ∈ Icc (1 : ℝ) 2 := by simpa using cexθ_mem t
  have hA : cex.A t = 10 * 2 ^ t := cex_A t
  have hA1 : (10 : ℝ) ≤ cex.A t := by rw [hA]; nlinarith [one_le_pow₀ (M₀ := ℝ) (by norm_num : (1 : ℝ) ≤ 2) (n := t)]
  have hinv : 1 / κ = cex.A t * L := cex_inv_κ t
  set c := min (y / κ) (θb / κ) with hc
  have hc1 : 1 / κ ≤ c := le_min (div_le_div_of_nonneg_right hy.1 hκ.le)
    (div_le_div_of_nonneg_right hθb.1 hκ.le)
  have hc2 : c ≤ 2 / κ := (min_le_right _ _).trans (div_le_div_of_nonneg_right hθb.2 hκ.le)
  have hκc1 : 1 ≤ κ * c := by
    have := mul_le_mul_of_nonneg_left hc1 hκ.le; rwa [mul_one_div_cancel hκ.ne'] at this
  have hκc2 : κ * c ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hc2 hκ.le
    rwa [show κ * (2 / κ) = 2 by field_simp] at this
  have hinvA : 10 ≤ 1 / κ := by rw [hinv]; nlinarith
  have hcpos : 1 ≤ c := by linarith
  have hcle : c ≤ 30 * 2 ^ t := by
    have : 2 / κ = 2 * (1 / κ) := by ring
    rw [this, hinv, hA] at hc2
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) t]
  have hlog0 : 0 ≤ log c := log_nonneg hcpos
  have hlog1 : log c ≤ 29 + t := by
    have h1 := log_le_log (by linarith) hcle
    rw [log_mul (by norm_num) (by positivity), log_pow] at h1
    have h30 : log 30 ≤ 29 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 30)]
    have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : (t : ℝ) * log 2 ≤ t := mul_le_of_le_one_right (Nat.cast_nonneg t) h2
    linarith
  have hylog : y * log c ≤ 2 * (29 + t) :=
    mul_le_mul hy.2 hlog1 hlog0 (by norm_num)
  have hylog0 : 0 ≤ y * log c := mul_nonneg (by linarith [hy.1]) hlog0
  have hw : κ * (θb / κ) = θb := by field_simp
  have hwA : θb / κ / cex.A t = θb * L := by
    have hκAL : κ * (cex.A t * L) = 1 := by rw [← hinv]; field_simp
    rw [div_div, div_eq_iff (by positivity)]
    linear_combination (-θb) * hκAL
  have hH : cex.hstar cexP cexθ t y = y * log c + (θb - κ * c) - θb * L := by
    rw [hstar, cex_cstar, cex_wstar, ← hc, ← hwA, mul_sub, hw]
    simp [crra, cex_γ]
    rfl
  rw [hH, abs_le]
  have : θb * L ≤ 3 := by nlinarith [hθb.2, hL.2]
  have : 1 ≤ θb * L := by nlinarith [hθb.1, hL.1]
  constructor <;> nlinarith [hθb.1, hθb.2]

/-- The counterexample satisfies the hypotheses of Lemma 3.1 of the note. -/
lemma cex_lemma_3_1_hyps :
    Tendsto (fun t => cex.β ^ t * cex.κ cexP t * cex.wstar cexP cexθ t) atTop (𝓝 0) ∧
      Summable fun t => cex.β ^ t * cex.Vstar cexP cexθ t := by
  constructor
  · have heq : ∀ t, cex.β ^ t * cex.κ cexP t * cex.wstar cexP cexθ t = (9 / 10) ^ t * cexθ t :=
      fun t => by
        rw [cex_wstar, cex_β, mul_assoc]
        congr 1
        field_simp [(cex_κ_pos t).ne']
    simp only [heq]
    have hg : Tendsto (fun t : ℕ => (9 / 10 : ℝ) ^ t * 2) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
        (by norm_num)).mul_const 2
    refine squeeze_zero (fun t => mul_nonneg (by positivity) (by linarith [(cexθ_mem t).1, cex_θL]))
      (fun t => mul_le_mul_of_nonneg_left (by simpa using (cexθ_mem t).2) (by positivity)) hg
  · have hg : Summable fun t : ℕ => (9 / 10 : ℝ) ^ t * (70 + 2 * t) := by
      have h1 := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
        (by norm_num)).mul_left 70
      have h2 := (summable_pow_mul_geometric_of_norm_lt_one 1
        (by norm_num : ‖(9 / 10 : ℝ)‖ < 1)).mul_left 2
      refine (h1.add h2).congr fun t => ?_
      simp only [pow_one]
      ring
    refine Summable.of_norm_bounded hg fun t => ?_
    have hV : cex.Vstar cexP cexθ t =
        cex.hstar cexP cexθ t 1 / 2 + cex.hstar cexP cexθ t 2 / 2 := by
      rw [Vstar, cex_integral]
    have h1 := cex_hstar_bound t (y := 1) (by norm_num)
    have h2 := cex_hstar_bound t (y := 2) (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (by rw [cex_β]; norm_num) t), cex_β, hV]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |cex.hstar cexP cexθ t 1 / 2 + cex.hstar cexP cexθ t 2 / 2|
        ≤ |cex.hstar cexP cexθ t 1| / 2 + |cex.hstar cexP cexθ t 2| / 2 := by
          rw [← abs_two, ← abs_div, ← abs_div]
          simpa using abs_add_le (cex.hstar cexP cexθ t 1 / 2) (cex.hstar cexP cexθ t 2 / 2)
      _ ≤ 70 + 2 * t := by linarith

/-- **The counterexample is an equilibrium with optimizing agents.** On any probability space
carrying i.i.d. shocks with law `F` (one exists by `shocks_infinitePi`), the candidate plan
built from the equilibrium path of Proposition 3.2 of the note is optimal (Lemma 3.1 of the
note). -/
theorem cex_optimal {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (θ : ℕ → Ω → ℝ) (hS : cex.Shocks ℙ θ) (x0 : ℝ) :
    cex.Feasible ℙ θ cexP (cex.candidate θ cexP cexθ) ∧
      Tendsto (cex.J ℙ θ cexP x0 (cex.candidate θ cexP cexθ)) atTop
        (𝓝 ((cexP 0 + cex.D 0) * x0 / cex.A 0 + ∑' t, cex.β ^ t * cex.Vstar cexP cexθ t)) ∧
      ∀ p, cex.Feasible ℙ θ cexP p →
        limsup (fun T => (cex.J ℙ θ cexP x0 p T : EReal)) atTop ≤
          (((cexP 0 + cex.D 0) * x0 / cex.A 0 + ∑' t, cex.β ^ t * cex.Vstar cexP cexθ t : ℝ) :
            EReal) :=
  lemma_3_1 hS cexP_pos cexθ_mem cex_h34a cex_lemma_3_1_hyps.1 cex_lemma_3_1_hyps.2 x0

end BubbleNecessity
