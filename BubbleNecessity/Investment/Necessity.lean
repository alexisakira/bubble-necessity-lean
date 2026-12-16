import BubbleNecessity.Common.GrowthRate
import BubbleNecessity.Common.PerronFrobenius

/-!
# Bewley model with idiosyncratic investment shocks (Theorem 4 of HT)

Agents have log utility with discount factor `β ∈ (0, 1)`. Productivity follows a Markov chain on
`{z_0, …, z_N}` with `z_0 = 0 < z_n` for `n ≥ 1` and transition matrix `π`. Let
`A = (β z_n π_{nn'})`.

**Reduced-form equilibrium** (`IsEquilibriumPath`). With log utility, each agent consumes
`(1 - β) w` and invests the savings `β w` in the better of the technology and the asset, so
individual wealth evolves by `w' = β max{z, R_t} w` (eq. (A16) of HT). By the law of large
numbers, the aggregate wealth `W_{n,t}` of type `n` satisfies (A17) of HT,
`W_{n',t+1} = ∑_n π_{nn'} β max{z_n, R_t} W_{nt}`. Type 0 agents can save only in the asset, and
nobody shorts it, so `P_t ≥ β W_{0t}`. These three facts (with positive initial wealth) are the
equilibrium conditions used in the proof; the agent-level derivation is not formalized.

**Main result** (`bubble_necessity`). If `G > 0` has a positive left eigenvector `u' A = G u'`
and `G_d < G`, every equilibrium is asymptotically bubbly with `P_t ≥ ε G^t`. Theorem 4 of HT
(`G = ρ(A)`) follows from the Perron–Frobenius part, which supplies the eigenvector under
Assumption 3 of HT.
-/

open Set Filter Matrix Finset

namespace BubbleNecessity

/-- The Bewley model with idiosyncratic investment shocks of §4.2 of HT. -/
structure InvestmentEconomy (N : ℕ) where
  β : ℝ
  z : Fin (N + 1) → ℝ
  π : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ
  D : ℕ → ℝ
  β_pos : 0 < β
  β_lt_one : β < 1
  z_zero : z 0 = 0
  z_pos : ∀ n, n ≠ 0 → 0 < z n
  π_nonneg : ∀ n n', 0 ≤ π n n'
  π_sum : ∀ n, ∑ n', π n n' = 1
  D_nonneg : ∀ t, 0 ≤ D t

namespace InvestmentEconomy

variable {N : ℕ} (E : InvestmentEconomy N)

/-- The matrix `A = (β z_n π_{nn'})`. -/
def A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun n n' => E.β * E.z n * E.π n n'

/-- The gross risk-free rate `R_t = (P_{t+1} + D_{t+1}) / P_t`. -/
noncomputable def R (P : ℕ → ℝ) (t : ℕ) : ℝ := (P (t + 1) + E.D (t + 1)) / P t

/-- Equilibrium in reduced form: aggregate wealth `W t n` of type `n` agents evolves by (A17) of
HT, initial wealth is positive, and the type 0 agents' savings are held in the asset. -/
structure IsEquilibriumPath (P : ℕ → ℝ) (W : ℕ → Fin (N + 1) → ℝ) : Prop where
  W0_pos : ∀ n, 0 < W 0 n
  wealth : ∀ t n', W (t + 1) n' = ∑ n, E.π n n' * (E.β * max (E.z n) (E.R P t) * W t n)
  price : ∀ t, E.β * W t 0 ≤ P t

lemma z_nonneg (n : Fin (N + 1)) : 0 ≤ E.z n := by
  by_cases h : n = 0
  · rw [h, E.z_zero]
  · exact (E.z_pos n h).le

lemma A_nonneg (n n' : Fin (N + 1)) : 0 ≤ E.A n n' :=
  mul_nonneg (mul_nonneg E.β_pos.le (E.z_nonneg n)) (E.π_nonneg n n')

lemma pow_A_nonneg (t : ℕ) (n n' : Fin (N + 1)) : 0 ≤ (E.A ^ t) n n' := by
  induction t generalizing n' with
  | zero =>
    rw [pow_zero, one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih k) (E.A_nonneg k n')

/-- `x ↦ x' M` is monotone for a nonnegative matrix `M`. -/
lemma vecMul_mono {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {x y : Fin (N + 1) → ℝ} (h : ∀ i, x i ≤ y i) (j : Fin (N + 1)) :
    (x ᵥ* M) j ≤ (y ᵥ* M) j := by
  simp only [vecMul, dotProduct]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hM i j)

/-- **Lemma A6 of HT**: `v_t' ≥ v_0' A^t`. -/
lemma wealth_ge {P : ℕ → ℝ} {W : ℕ → Fin (N + 1) → ℝ} (hE : E.IsEquilibriumPath P W) (t : ℕ)
    (n : Fin (N + 1)) : (W 0 ᵥ* E.A ^ t) n ≤ W t n := by
  have hv0 : ∀ t n, 0 ≤ (W 0 ᵥ* E.A ^ t) n := fun t n => by
    simp only [vecMul, dotProduct]
    exact sum_nonneg fun k _ => mul_nonneg (hE.W0_pos k).le (E.pow_A_nonneg t k n)
  induction t generalizing n with
  | zero => rw [pow_zero, vecMul_one]
  | succ t ih =>
    have hW : ∀ k, 0 ≤ W t k := fun k => (hv0 t k).trans (ih k)
    calc (W 0 ᵥ* E.A ^ (t + 1)) n = ((W 0 ᵥ* E.A ^ t) ᵥ* E.A) n := by
          rw [pow_succ, vecMul_vecMul]
      _ ≤ (W t ᵥ* E.A) n := vecMul_mono E.A_nonneg ih n
      _ ≤ W (t + 1) n := by
          rw [hE.wealth t n]
          simp only [vecMul, dotProduct, A, of_apply]
          refine sum_le_sum fun k _ => ?_
          have h1 : E.β * E.z k * W t k ≤ E.β * max (E.z k) (E.R P t) * W t k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left _ _) E.β_pos.le) (hW k)
          calc W t k * (E.β * E.z k * E.π k n) = E.π k n * (E.β * E.z k * W t k) := by ring
            _ ≤ E.π k n * (E.β * max (E.z k) (E.R P t) * W t k) :=
              mul_le_mul_of_nonneg_left h1 (E.π_nonneg k n)

lemma vecMul_pow_eigen {u : Fin (N + 1) → ℝ} {G : ℝ} (heig : u ᵥ* E.A = G • u) (t : ℕ) :
    u ᵥ* E.A ^ t = G ^ t • u := by
  induction t with
  | zero => rw [pow_zero, vecMul_one, pow_zero, one_smul]
  | succ t ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, heig, smul_smul, pow_succ]

/-- **Lemma A7 of HT**, given a positive left eigenvector: `W_{0t} ≥ w_0 G^t`. -/
lemma wealth0_ge {u : Fin (N + 1) → ℝ} {G : ℝ} (hu : ∀ n, 0 < u n)
    (heig : u ᵥ* E.A = G • u) {P : ℕ → ℝ} {W : ℕ → Fin (N + 1) → ℝ}
    (hE : E.IsEquilibriumPath P W) : ∃ w0 > 0, ∀ t, w0 * G ^ t ≤ W t 0 := by
  obtain ⟨n0, -, hn0⟩ := exists_min_image univ (fun n => W 0 n / u n) univ_nonempty
  set ε := W 0 n0 / u n0 with hε
  have hεpos : 0 < ε := div_pos (hE.W0_pos n0) (hu n0)
  have hle : ∀ n, (ε • u) n ≤ W 0 n := fun n => by
    rw [Pi.smul_apply, smul_eq_mul]
    exact (le_div_iff₀ (hu n)).1 (hn0 n (mem_univ _))
  refine ⟨ε * u 0, mul_pos hεpos (hu 0), fun t => ?_⟩
  have h1 := vecMul_mono (E.pow_A_nonneg t) hle 0
  rw [smul_vecMul, E.vecMul_pow_eigen heig t] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  calc ε * u 0 * G ^ t = ε * (G ^ t * u 0) := by ring
    _ ≤ (W 0 ᵥ* E.A ^ t) 0 := h1
    _ ≤ W t 0 := E.wealth_ge hE t 0

/-- **Theorem 4 of HT**, given a positive left eigenvector `u' A = G u'` with `G > 0`: if
`G_d < G`, every equilibrium is asymptotically bubbly, with `P_t ≥ ε G^t` for all `t`. -/
theorem bubble_necessity {u : Fin (N + 1) → ℝ} {G : ℝ} (hu : ∀ n, 0 < u n) (hG : 0 < G)
    (heig : u ᵥ* E.A = G • u) (hGd : Gd E.D < G) {P : ℕ → ℝ} {W : ℕ → Fin (N + 1) → ℝ}
    (hE : E.IsEquilibriumPath P W) :
    (∃ ε > 0, ∀ t, ε * G ^ t ≤ P t) ∧ IsAsymptoticallyBubbly (fun t => G ^ t) E.D P := by
  obtain ⟨w0, hw0, hW⟩ := E.wealth0_ge hu heig hE
  set a : ℕ → ℝ := fun t => E.β * w0 * G ^ t with ha
  have hapos : ∀ t, 0 < a t := fun t => by positivity [E.β_pos]
  have haP : ∀ t, a t ≤ P t := fun t => by
    calc a t = E.β * (w0 * G ^ t) := by rw [ha]; ring
      _ ≤ E.β * W t 0 := mul_le_mul_of_nonneg_left (hW t) E.β_pos.le
      _ ≤ P t := hE.price t
  have hPpos : ∀ t, 0 < P t := fun t => (hapos t).trans_le (haP t)
  have hsa : Summable fun t => E.D t / a t := by
    refine summable_div_of_Gd_lt E.D_nonneg hapos hGd (Eventually.of_forall fun t => ?_)
    rw [ha]
    simp only
    rw [pow_succ, le_div_iff₀ (by positivity [E.β_pos])]
    ring_nf
    rfl
  have hs : Summable fun t => E.D t / P t :=
    hsa.of_nonneg_of_le (fun t => div_nonneg (E.D_nonneg t) (hPpos t).le)
      fun t => div_le_div_of_nonneg_left (E.D_nonneg t) (hapos t) (haP t)
  refine ⟨⟨E.β * w0, by positivity [E.β_pos], haP⟩,
    isBubbly_of_summable E.D_nonneg hPpos hs, E.β * w0, by positivity [E.β_pos],
    Eventually.of_forall haP⟩

/-! ## Theorem 4 of HT with `G = ρ(A)` -/

/-- Assumption 3 of HT: `Π` and its `N × N` submatrix `Π_1 = (π_{nn'})_{n,n' ≥ 1}` are
irreducible. -/
structure Assumption3 : Prop where
  irred : E.π.IsIrreducible
  irred1 : (Matrix.of fun i j : Fin N => E.π i.succ j.succ).IsIrreducible

/-- The submatrix `A_1 = (β z_n π_{nn'})_{n,n' ≥ 1}`. -/
def A1 : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => E.A i.succ j.succ

lemma A_zero_row (j : Fin (N + 1)) : E.A 0 j = 0 := by simp [A, E.z_zero]

lemma A1_isIrreducible (h : E.Assumption3) : E.A1.IsIrreducible := by
  have hq : toQuiver E.A1 = toQuiver (Matrix.of fun i j : Fin N => E.π i.succ j.succ) := by
    unfold toQuiver
    congr 1
    funext i j
    have hc : 0 < E.β * E.z i.succ := mul_pos E.β_pos (E.z_pos _ (Fin.succ_ne_zero i))
    have : (0 < E.A1 i j) = (0 < (Matrix.of fun i j : Fin N => E.π i.succ j.succ) i j) := by
      apply propext
      simp only [A1, A, of_apply]
      exact ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩
    rw [this]
  refine ⟨fun i j => E.A_nonneg _ _, ?_⟩
  rw [hq]
  exact h.irred1.connected

/-- Irreducibility of `Π` gives some `n ≥ 1` with `π_{n0} > 0` (so `b_1 ≠ 0` in (A18) of HT). -/
lemma exists_pi_pos (h : E.Assumption3) (hN : 0 < N) : ∃ i : Fin N, 0 < E.π i.succ 0 := by
  by_contra hcon
  push Not at hcon
  have hzero : ∀ k, ∀ i : Fin N, (E.π ^ k) i.succ 0 = 0 := by
    intro k
    induction k with
    | zero => intro i; rw [pow_zero, one_apply_ne (Fin.succ_ne_zero i)]
    | succ k ih =>
      intro i
      rw [pow_succ, mul_apply, Fin.sum_univ_succ, ih i, zero_mul, zero_add]
      exact sum_eq_zero fun l _ => by
        rw [le_antisymm (hcon l) (E.π_nonneg _ _), mul_zero]
  obtain ⟨k, -, hk⟩ := (isIrreducible_iff_exists_pow_pos E.π_nonneg).1 h.irred
    (Fin.succ ⟨0, hN⟩) 0
  rw [hzero k] at hk
  exact lt_irrefl 0 hk

/-- Every nonzero eigenvalue of `A` is an eigenvalue of `A_1`. -/
lemma mem_spectrum_A1 {μ : ℂ} (hμ : μ ∈ spectrum ℂ (E.A.map (algebraMap ℝ ℂ))) (hμ0 : μ ≠ 0) :
    μ ∈ spectrum ℂ (E.A1.map (algebraMap ℝ ℂ)) := by
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_mulVec _ μ).1 hμ
  have hrow : ∀ i, (E.A.map (algebraMap ℝ ℂ) *ᵥ v) i =
      (algebraMap ℝ ℂ) (E.A i 0) * v 0 +
        ∑ k : Fin N, (algebraMap ℝ ℂ) (E.A i k.succ) * v k.succ := fun i => by
    simp only [mulVec, dotProduct, map_apply]
    rw [Fin.sum_univ_succ]
  have h0 : v 0 = 0 := by
    have := congrFun hv 0
    rw [hrow 0] at this
    simp only [A_zero_row, map_zero, zero_mul, zero_add, sum_const_zero, Pi.smul_apply,
      smul_eq_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hμ0
  rw [mem_spectrum_iff_exists_mulVec]
  refine ⟨fun i => v i.succ, fun h => hv0 (funext fun j => ?_), funext fun i => ?_⟩
  · refine Fin.cases h0 (fun i => ?_) j
    exact congrFun h i
  · have := congrFun hv i.succ
    rw [hrow i.succ, h0, mul_zero, zero_add] at this
    simpa [A1, mulVec, dotProduct] using this

/-- **Theorem 4 of HT.** Under Assumption 3 of HT, if `0 < G_d < G = ρ(A)`, every equilibrium is
asymptotically bubbly, with `P_t ≥ ε G^t` for all `t`. -/
theorem HT_theorem_4 (h3 : E.Assumption3) (hGd0 : 0 < Gd E.D)
    (hGd : Gd E.D < (specRad E.A : EReal)) {P : ℕ → ℝ} {W : ℕ → Fin (N + 1) → ℝ}
    (hE : E.IsEquilibriumPath P W) :
    (∃ ε > 0, ∀ t, ε * specRad E.A ^ t ≤ P t) ∧
      IsAsymptoticallyBubbly (fun t => specRad E.A ^ t) E.D P := by
  have hG : 0 < specRad E.A := EReal.coe_pos.1 (hGd0.trans hGd)
  -- `ρ(A) = 0` when `N = 0`, so `N ≥ 1`
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := by
    rcases N with _ | M
    · exfalso
      have : specRad E.A ≤ 0 := by
        refine Real.sSup_le ?_ le_rfl
        rintro _ ⟨μ, hμ, rfl⟩
        show ‖μ‖ ≤ 0
        by_contra hpos
        have hμ0 : μ ≠ 0 := fun h => hpos (by rw [h, norm_zero])
        obtain ⟨v, hv0, -⟩ := (mem_spectrum_iff_exists_mulVec _ μ).1 (E.mem_spectrum_A1 hμ hμ0)
        exact hv0 (funext fun i => Fin.elim0 i)
      linarith
    · exact ⟨M, rfl⟩
  -- the Perron vector `y` of `A_1`, with eigenvalue `r`
  obtain ⟨r, y, hy, hyr⟩ := exists_pos_left_eigenvector (E.A1_isIrreducible h3)
  have hA1 : ∀ i j, 0 ≤ E.A1 i j := fun i j => E.A_nonneg _ _
  have hr0 : 0 ≤ r := by
    have h1 := congrFun hyr 0
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 := vecMul_nonneg (fun k => (hy k).le) hA1 0
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_left h2 (hy 0)
  -- `ρ(A) ≤ r`, so `r > 0`
  have hGr : specRad E.A ≤ r := by
    refine Real.sSup_le ?_ hr0
    rintro _ ⟨μ, hμ, rfl⟩
    show ‖μ‖ ≤ r
    by_cases hμ0 : μ = 0
    · rw [hμ0, norm_zero]; exact hr0
    · exact norm_le_of_pos_left_eigenvector hA1 hy hyr (E.mem_spectrum_A1 hμ hμ0)
  have hr : 0 < r := hG.trans_le hGr
  -- the positive left eigenvector `u = (u_0, y)` of `A`
  set S := ∑ i, y i * E.A i.succ 0 with hS
  have hSpos : 0 < S := by
    obtain ⟨i, hi⟩ := E.exists_pi_pos h3 (Nat.succ_pos M)
    exact sum_pos' (fun k _ => mul_nonneg (hy k).le (E.A_nonneg _ _))
      ⟨i, mem_univ _, mul_pos (hy i) (mul_pos (mul_pos E.β_pos
        (E.z_pos _ (Fin.succ_ne_zero i))) hi)⟩
  set u : Fin (M + 2) → ℝ := Fin.cases (S / r) y with hu
  have hupos : ∀ n, 0 < u n := fun n => Fin.cases (div_pos hSpos hr) (fun i => hy i) n
  have hueig : u ᵥ* E.A = r • u := by
    funext j
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_succ, A_zero_row, mul_zero, zero_add]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [hu, Fin.cases_zero, Fin.cases_succ]
      rw [← hS]
      field_simp
    · simp only [hu, Fin.cases_succ]
      have := congrFun hyr j
      simpa [A1, vecMul, dotProduct] using this
  have hρ : specRad E.A = r :=
    specRad_eq_of_pos_left_eigenvector E.A_nonneg hupos hueig
  rw [hρ] at hGd ⊢
  exact E.bubble_necessity hupos hr hueig hGd hE

end InvestmentEconomy

end BubbleNecessity
