import BubbleNecessity.Examples.LogUtility

/-!
# Innovation and stock market bubble (Proposition 3 of HT)

Firms produce with the CES function `F(K, L) = (α K^ρ + (1-α) L^ρ)^{1/ρ}`, `ρ = 1 - 1/σ`, from
capital `K_t = K_0 G_K^t` and labor `L_t = L_0 G_L^t`. Profit maximization gives `r_t = F_K` and
`w_t = F_L`. The initial old own the stock market index, a claim to the aggregate rents
`D_t = r_t K_t`; the young have utility `(1 - β) log y + β log z`, labor income `w_t L_t`, and buy
the index (`x_t = 1`).

`proposition_3`: the equilibrium is unique (`P_t = β w_t L_t`) and has a bubble iff
`(σ - 1)(G_K - G_L) < 0`. We take `σ ≠ 1`, where the CES formula is defined.
-/

open Real Set Filter

namespace BubbleNecessity

/-- The economy of §3.3 of HT with a CES production function. -/
structure CESEconomy where
  β : ℝ
  α : ℝ
  σ : ℝ
  K0 : ℝ
  L0 : ℝ
  gK : ℝ
  gL : ℝ
  β_pos : 0 < β
  β_lt_one : β < 1
  α_pos : 0 < α
  α_lt_one : α < 1
  σ_pos : 0 < σ
  σ_ne_one : σ ≠ 1
  K0_pos : 0 < K0
  L0_pos : 0 < L0
  gK_pos : 0 < gK
  gL_pos : 0 < gL

namespace CESEconomy

variable (E : CESEconomy)

/-- `ρ = 1 - 1/σ`. -/
noncomputable def ρ : ℝ := 1 - 1 / E.σ

/-- The CES production function. -/
noncomputable def F (K L : ℝ) : ℝ := (E.α * K ^ E.ρ + (1 - E.α) * L ^ E.ρ) ^ (1 / E.ρ)

noncomputable def K (t : ℕ) : ℝ := E.K0 * E.gK ^ t
noncomputable def L (t : ℕ) : ℝ := E.L0 * E.gL ^ t

/-- Rental rate `r_t = F_K(K_t, L_t)`. -/
noncomputable def r (t : ℕ) : ℝ := deriv (fun k => E.F k (E.L t)) (E.K t)

/-- Wage `w_t = F_L(K_t, L_t)`. -/
noncomputable def w (t : ℕ) : ℝ := deriv (fun l => E.F (E.K t) l) (E.L t)

/-- Dividend of the stock market index: aggregate rents `D_t = r_t K_t`. -/
noncomputable def D (t : ℕ) : ℝ := E.r t * E.K t

/-- Equilibrium: the young buy the whole index. -/
def IsEquilibrium (P : ℕ → ℝ) : Prop :=
  ∀ t, IsLogOptimal E.β (E.w t * E.L t) (P t) (P (t + 1) + E.D (t + 1)) 1

lemma ρ_ne_zero : E.ρ ≠ 0 := by
  unfold ρ
  intro h
  have : 1 / E.σ = 1 := by linarith
  rw [div_eq_one_iff_eq E.σ_pos.ne'] at this
  exact E.σ_ne_one this.symm

lemma K_pos (t : ℕ) : 0 < E.K t := mul_pos E.K0_pos (pow_pos E.gK_pos t)
lemma L_pos (t : ℕ) : 0 < E.L t := mul_pos E.L0_pos (pow_pos E.gL_pos t)

/-- `S = α K^ρ + (1-α) L^ρ`. -/
noncomputable def S (k l : ℝ) : ℝ := E.α * k ^ E.ρ + (1 - E.α) * l ^ E.ρ

lemma S_pos {k l : ℝ} (hk : 0 < k) (hl : 0 < l) : 0 < E.S k l :=
  add_pos (mul_pos E.α_pos (rpow_pos_of_pos hk _))
    (mul_pos (by linarith [E.α_lt_one]) (rpow_pos_of_pos hl _))

/-- `F_K K = α K^ρ S^{1/ρ - 1}`. -/
lemma r_mul_K (t : ℕ) : E.r t * E.K t = E.α * E.K t ^ E.ρ * E.S (E.K t) (E.L t) ^ (1 / E.ρ - 1) := by
  have hk := E.K_pos t
  have hS := E.S_pos hk (E.L_pos t)
  have hd : HasDerivAt (fun k => E.F k (E.L t))
      (E.α * (E.ρ * E.K t ^ (E.ρ - 1)) * (1 / E.ρ) * E.S (E.K t) (E.L t) ^ (1 / E.ρ - 1)) (E.K t) :=
    (((hasDerivAt_rpow_const (p := E.ρ) (Or.inl hk.ne')).const_mul E.α).add_const
      ((1 - E.α) * E.L t ^ E.ρ)).rpow_const (Or.inl hS.ne')
  rw [r, hd.deriv, rpow_sub_one hk.ne']
  field_simp [E.ρ_ne_zero]

/-- `F_L L = (1-α) L^ρ S^{1/ρ - 1}`. -/
lemma w_mul_L (t : ℕ) :
    E.w t * E.L t = (1 - E.α) * E.L t ^ E.ρ * E.S (E.K t) (E.L t) ^ (1 / E.ρ - 1) := by
  have hl := E.L_pos t
  have hS := E.S_pos (E.K_pos t) hl
  have hd : HasDerivAt (fun l => E.F (E.K t) l)
      ((1 - E.α) * (E.ρ * E.L t ^ (E.ρ - 1)) * (1 / E.ρ) * E.S (E.K t) (E.L t) ^ (1 / E.ρ - 1))
      (E.L t) :=
    (((hasDerivAt_rpow_const (p := E.ρ) (Or.inl hl.ne')).const_mul (1 - E.α)).const_add
      (E.α * E.K t ^ E.ρ)).rpow_const (Or.inl hS.ne')
  rw [w, hd.deriv, rpow_sub_one hl.ne']
  field_simp [E.ρ_ne_zero]

lemma wL_pos (t : ℕ) : 0 < E.w t * E.L t := by
  rw [w_mul_L]
  exact mul_pos (mul_pos (by linarith [E.α_lt_one]) (rpow_pos_of_pos (E.L_pos t) _))
    (rpow_pos_of_pos (E.S_pos (E.K_pos t) (E.L_pos t)) _)

lemma D_pos (t : ℕ) : 0 < E.D t := by
  rw [D, r_mul_K]
  exact mul_pos (mul_pos E.α_pos (rpow_pos_of_pos (E.K_pos t) _))
    (rpow_pos_of_pos (E.S_pos (E.K_pos t) (E.L_pos t)) _)

/-- The dividend yield (eq. (5) of HT): `D_t / (β w_t L_t) = c q^t` with
`q = (G_K / G_L)^ρ`. -/
lemma yield_eq (t : ℕ) : E.D t / (E.β * (E.w t * E.L t)) =
    E.α / (E.β * (1 - E.α)) * (E.K0 / E.L0) ^ E.ρ * ((E.gK / E.gL) ^ E.ρ) ^ t := by
  have hS := E.S_pos (E.K_pos t) (E.L_pos t)
  have hα1 : 0 < 1 - E.α := by linarith [E.α_lt_one]
  rw [D, r_mul_K, w_mul_L]
  have hKL : E.K t ^ E.ρ / E.L t ^ E.ρ = (E.K0 / E.L0) ^ E.ρ * ((E.gK / E.gL) ^ E.ρ) ^ t := by
    rw [← div_rpow (E.K_pos t).le (E.L_pos t).le, K, L, mul_div_mul_comm, ← div_pow,
      mul_rpow (div_pos E.K0_pos E.L0_pos).le (pow_pos (div_pos E.gK_pos E.gL_pos) t).le,
      ← rpow_pow_comm (div_pos E.gK_pos E.gL_pos).le]
  have hpos := rpow_pos_of_pos hS (1 / E.ρ - 1)
  have hL := rpow_pos_of_pos (E.L_pos t) E.ρ
  rw [mul_assoc (E.α / (E.β * (1 - E.α))), ← hKL]
  field_simp

/-- `(G_K / G_L)^ρ < 1` iff `(σ - 1)(G_K - G_L) < 0`. -/
lemma q_lt_one_iff : (E.gK / E.gL) ^ E.ρ < 1 ↔ (E.σ - 1) * (E.gK - E.gL) < 0 := by
  have hq := div_pos E.gK_pos E.gL_pos
  have hρneg : E.ρ < 0 ↔ E.σ < 1 := by
    unfold ρ
    rw [sub_neg, lt_div_iff₀ E.σ_pos, one_mul]
  have hρpos : 0 < E.ρ ↔ 1 < E.σ := by
    unfold ρ
    rw [sub_pos, div_lt_iff₀ E.σ_pos, one_mul]
  rw [rpow_lt_one_iff_of_pos hq, one_lt_div E.gL_pos, div_lt_one E.gL_pos, hρneg, hρpos,
    mul_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩

/-- **Proposition 3 of HT.** The equilibrium is unique, with `P_t = β w_t L_t`, and it has a
stock market bubble iff `(σ - 1)(G_K - G_L) < 0`. -/
theorem proposition_3 :
    (∃! P, E.IsEquilibrium P) ∧
      ∀ P, E.IsEquilibrium P → (IsBubbly E.D P ↔ (E.σ - 1) * (E.gK - E.gL) < 0) := by
  have hP : ∀ P, E.IsEquilibrium P → ∀ t, P t = E.β * (E.w t * E.L t) := fun P hP t => by
    have hR : 0 < P (t + 1) + E.D (t + 1) := by have := (hP t).2.1; linarith
    exact (isLogOptimal_one_iff E.β_pos E.β_lt_one (E.wL_pos t) hR).1 (hP t)
  refine ⟨⟨fun t => E.β * (E.w t * E.L t), fun t => ?_, fun P hP' => funext (hP P hP')⟩,
    fun P hP' => ?_⟩
  · have hR : 0 < E.β * (E.w (t + 1) * E.L (t + 1)) + E.D (t + 1) :=
      add_pos (mul_pos E.β_pos (E.wL_pos _)) (E.D_pos _)
    exact (isLogOptimal_one_iff E.β_pos E.β_lt_one (E.wL_pos t) hR).2 rfl
  · have hPeq := hP P hP'
    have hPpos : ∀ t, 0 < P t := fun t => by rw [hPeq]; exact mul_pos E.β_pos (E.wL_pos t)
    rw [isBubbly_iff_summable (fun t => (E.D_pos t).le) hPpos, ← q_lt_one_iff]
    have hyield : (fun t => E.D t / P t) = fun t =>
        E.α / (E.β * (1 - E.α)) * (E.K0 / E.L0) ^ E.ρ * ((E.gK / E.gL) ^ E.ρ) ^ t := by
      funext t; rw [hPeq, yield_eq]
    have hc : E.α / (E.β * (1 - E.α)) * (E.K0 / E.L0) ^ E.ρ ≠ 0 := by
      have := E.β_pos
      have : 0 < 1 - E.α := by linarith [E.α_lt_one]
      have := rpow_pos_of_pos (div_pos E.K0_pos E.L0_pos) E.ρ
      have := E.α_pos
      positivity
    rw [hyield, summable_mul_left_iff hc, summable_geometric_iff_norm_lt_one,
      Real.norm_of_nonneg (rpow_nonneg (div_pos E.gK_pos E.gL_pos).le _)]

end CESEconomy

end BubbleNecessity
