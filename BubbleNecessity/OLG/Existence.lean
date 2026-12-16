import BubbleNecessity.OLG.Utility

/-!
# Existence of equilibrium (Theorem 1 of HT, with the repairs of §4 of the note)

The OLG economy with utility functions: endowments `a_t > 0`, `b_t ≥ 0`, dividends `D_t ≥ 0`,
and for each generation a utility `U_t` with marginal rate of substitution `M_t` satisfying
`IsUtility` (Assumption 1 of HT and Assumption 1 of the note).

An equilibrium is a price sequence `P` such that, for all `t`, buying the whole asset (`x = 1`)
solves the problem of the young (market clearing). The initial old consume `b_0 + P_0 + D_0` and
commodity market clearing then hold by construction.

Proof (the note's repair of HT's truncation argument):
* `c t > 0`: lower bounds defined backward from the dividend dates (`D_t > 0` infinitely
  often). A price `P_t ∈ [0, a_t]` satisfying (4.1) given `P_{t+1} ∈ [c_{t+1}, a_{t+1}]` is at
  least `c_t` (`c_le_of_foc`).
* For `P_{t+1} > 0`, eq. (4.1) has a solution `P_t ∈ [0, a_t]` by the intermediate value theorem
  (`exists_foc`; this replaces Lemma A2 of HT, which used a false monotonicity of `M`).
* The sets `𝒫_T` of `T`-equilibria in `∏ [c_t, a_t]` are closed, nested and nonempty, so their
  intersection is nonempty; Lemma 4.1 gives individual optimality.
-/

open Set Filter Topology

namespace BubbleNecessity

/-- The OLG economy with utility functions of §2 of HT. -/
structure UtilityOLG where
  a : ℕ → ℝ
  b : ℕ → ℝ
  D : ℕ → ℝ
  U : ℕ → ℝ × ℝ → ℝ
  M : ℕ → ℝ × ℝ → ℝ
  a_pos : ∀ t, 0 < a t
  b_nonneg : ∀ t, 0 ≤ b t
  D_nonneg : ∀ t, 0 ≤ D t
  utility : ∀ t, IsUtility (U t) (M t)

namespace UtilityOLG

variable (E : UtilityOLG)

/-- Competitive equilibrium: given prices, `x_t = 1` solves the problem (A1) of HT of the young
of every generation. -/
def IsEquilibrium (P : ℕ → ℝ) : Prop :=
  ∀ t, IsOptimal (E.U t) (E.a t) (E.b (t + 1)) (P t) (P (t + 1) + E.D (t + 1)) 1

/-- The right-hand side of the asset pricing equation (4.1) of the note (eq. (8) of HT):
`min{M_t(a_t - P_t, b_{t+1} + P_{t+1} + D_{t+1}) (P_{t+1} + D_{t+1}), a_t}`. -/
def focRHS (t : ℕ) (P P' : ℝ) : ℝ :=
  min (E.M t (E.a t - P, E.b (t + 1) + (P' + E.D (t + 1))) * (P' + E.D (t + 1))) (E.a t)

/-! ## Solving (4.1) at one date -/

/-- Replacement of Lemma A2 of HT: for `P_{t+1} + D_{t+1} > 0`, eq. (4.1) has a solution
`P_t ∈ [0, a_t]`. -/
lemma exists_foc (t : ℕ) {P' : ℝ} (hR : 0 < P' + E.D (t + 1)) :
    ∃ P ∈ Icc 0 (E.a t), P = E.focRHS t P P' := by
  have hU := E.utility t
  have ha := E.a_pos t
  set R := P' + E.D (t + 1) with hRdef
  have hz : 0 < E.b (t + 1) + R := by linarith [E.b_nonneg (t + 1)]
  set h : ℝ → ℝ := fun P => E.M t (E.a t - P, E.b (t + 1) + R) * R - P with hh
  have hcont : ContinuousOn h (Icc 0 (E.a t)) := by
    have h1 : ContinuousOn (fun P : ℝ => E.M t (E.a t - P, E.b (t + 1) + R)) (Icc 0 (E.a t)) :=
      hU.M_cont.comp (by fun_prop) fun P hP => mem_MDom (by linarith [hP.2]) hz
    exact (h1.mul continuousOn_const).sub continuousOn_id
  have h0 : 0 ≤ h 0 := by
    simp only [hh, sub_zero]
    exact mul_nonneg (hU.M_nonneg _ (mem_MDom ha.le hz)) hR.le
  by_cases hA : 0 ≤ h (E.a t)
  · refine ⟨E.a t, ⟨ha.le, le_rfl⟩, ?_⟩
    simp only [hh] at hA
    unfold focRHS
    rw [min_eq_right (by linarith)]
  · push Not at hA
    obtain ⟨P, hP, hP0⟩ := intermediate_value_Icc' ha.le hcont ⟨hA.le, h0⟩
    refine ⟨P, hP, ?_⟩
    simp only [hh] at hP0
    unfold focRHS
    rw [min_eq_left (by linarith [hP.2])]
    linarith

/-! ## Lower bounds -/

/-- The compact set `K_t = [a_t/2, a_t] × [b_{t+1} + e, b_{t+1} + e + a_{t+1} + D_{t+1}]`. -/
def K (t : ℕ) (e : ℝ) : Set (ℝ × ℝ) :=
  Icc (E.a t / 2) (E.a t) ×ˢ Icc (E.b (t + 1) + e) (E.b (t + 1) + e + E.a (t + 1) + E.D (t + 1))

/-- `min_{K_t} M_t`. -/
noncomputable def mK (t : ℕ) (e : ℝ) : ℝ := sInf (E.M t '' E.K t e)

lemma K_subset (t : ℕ) {e : ℝ} (he : 0 < e) : E.K t e ⊆ Qpos := by
  rintro ⟨y, z⟩ ⟨hy, hz⟩
  have := E.a_pos t
  exact mem_Qpos (by linarith [hy.1]) (by linarith [hz.1, E.b_nonneg (t + 1)])

lemma continuousOn_M_K (t : ℕ) {e : ℝ} (he : 0 < e) : ContinuousOn (E.M t) (E.K t e) :=
  (E.utility t).M_cont.mono fun _ hx =>
    let h := E.K_subset t he hx; mem_MDom (le_of_lt h.1) h.2

lemma mK_le (t : ℕ) {e : ℝ} (he : 0 < e) {x : ℝ × ℝ} (hx : x ∈ E.K t e) :
    E.mK t e ≤ E.M t x :=
  csInf_le ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (E.continuousOn_M_K t he)).bddBelow (mem_image_of_mem _ hx)

lemma mK_pos (t : ℕ) {e : ℝ} (he : 0 < e) : 0 < E.mK t e := by
  have hc : IsCompact (E.M t '' E.K t e) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (E.continuousOn_M_K t he)
  have hne : (E.K t e).Nonempty := ⟨(E.a t, E.b (t + 1) + e),
    ⟨by linarith [E.a_pos t], le_rfl⟩, ⟨le_rfl, by linarith [E.a_pos (t + 1), E.D_nonneg (t + 1)]⟩⟩
  obtain ⟨x, hx, hxe⟩ := hc.sInf_mem (hne.image _)
  rw [mK, ← hxe]
  have hq := E.K_subset t he hx
  rw [(E.utility t).M_eq _ hq]
  exact div_pos ((E.utility t).Uz_pos _ hq) ((E.utility t).Uy_pos _ hq)

/-- `min{a_t/2, e min_{K_t} M_t}`. -/
noncomputable def bnd (t : ℕ) (e : ℝ) : ℝ := min (E.a t / 2) (e * E.mK t e)

lemma bnd_pos (t : ℕ) {e : ℝ} (he : 0 < e) : 0 < E.bnd t e :=
  lt_min (half_pos (E.a_pos t)) (mul_pos he (E.mK_pos t he))

lemma bnd_le (t : ℕ) (e : ℝ) : E.bnd t e ≤ E.a t / 2 := min_le_left _ _

/-- If `P_{t+1} + D_{t+1} ≥ e > 0`, `P_{t+1} ≤ a_{t+1}`, and `P_t ≥ 0` satisfies (4.1), then
`P_t ≥ min{a_t/2, e min_{K_t} M_t}`. -/
lemma bnd_le_of_foc (t : ℕ) {e P P' : ℝ} (he : 0 < e) (heR : e ≤ P' + E.D (t + 1))
    (hP' : P' ≤ E.a (t + 1)) (hP : 0 ≤ P) (hfoc : P = E.focRHS t P P') : E.bnd t e ≤ P := by
  by_cases h : E.a t / 2 ≤ P
  · exact (E.bnd_le t e).trans h
  push Not at h
  have ha := E.a_pos t
  set X := E.M t (E.a t - P, E.b (t + 1) + (P' + E.D (t + 1))) * (P' + E.D (t + 1)) with hX
  have hPX : P = X := by
    unfold focRHS at hfoc
    rw [← hX] at hfoc
    rcases min_choice X (E.a t) with hm | hm
    · rw [hm] at hfoc; exact hfoc
    · rw [hm] at hfoc; linarith
  have hmem : (E.a t - P, E.b (t + 1) + (P' + E.D (t + 1))) ∈ E.K t e :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith [E.D_nonneg (t + 1)]⟩⟩
  have h1 := E.mK_le t he hmem
  have h2 := E.mK_pos t he
  have : e * E.mK t e ≤ X := by
    rw [hX]
    calc e * E.mK t e ≤ (P' + E.D (t + 1)) * E.mK t e := mul_le_mul_of_nonneg_right heR h2.le
      _ ≤ (P' + E.D (t + 1)) * E.M t (E.a t - P, E.b (t + 1) + (P' + E.D (t + 1))) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = _ := mul_comm _ _
  exact (min_le_right _ _).trans (hPX ▸ this)

/-- Dividends are positive infinitely often, in the form used below. -/
def DivIO : Prop := ∀ t, ∃ k, 0 < E.D (t + 1 + k)

variable {E}

/-- Steps from `t` to the next dividend date after `t`, minus one. -/
noncomputable def kk (hD : E.DivIO) (t : ℕ) : ℕ := Nat.find (hD t)

lemma kk_succ (hD : E.DivIO) {t k : ℕ} (h : kk hD t = k + 1) : kk hD (t + 1) = k := by
  unfold kk at h ⊢
  rw [Nat.find_eq_iff] at h ⊢
  refine ⟨by rw [show t + 1 + 1 + k = t + 1 + (k + 1) by ring]; exact h.1, fun n hn => ?_⟩
  rw [show t + 1 + 1 + n = t + 1 + (n + 1) by ring]
  exact h.2 (n + 1) (by omega)

variable (E) in
/-- Backward recursion from a dividend date `t + 1 + k`. -/
noncomputable def hAux : ℕ → ℕ → ℝ
  | 0, t => E.bnd t (E.D (t + 1))
  | k + 1, t => E.bnd t (hAux k (t + 1))

lemma hAux_pos : ∀ k t, 0 < E.D (t + 1 + k) → 0 < E.hAux k t := by
  intro k
  induction k with
  | zero => intro t h; exact E.bnd_pos t h
  | succ k ih =>
    intro t h
    exact E.bnd_pos t (ih (t + 1) (by rw [show t + 1 + 1 + k = t + 1 + (k + 1) by ring]; exact h))

lemma hAux_le (k t : ℕ) : E.hAux k t ≤ E.a t / 2 := by
  cases k <;> exact E.bnd_le _ _

/-- The lower bound `c_t` of the note. -/
noncomputable def c (hD : E.DivIO) (t : ℕ) : ℝ := E.hAux (kk hD t) t

lemma c_pos (hD : E.DivIO) (t : ℕ) : 0 < c hD t := hAux_pos _ _ (Nat.find_spec (hD t))

lemma c_le (hD : E.DivIO) (t : ℕ) : c hD t ≤ E.a t / 2 := hAux_le _ _

lemma c_le_a (hD : E.DivIO) (t : ℕ) : c hD t ≤ E.a t := by
  linarith [c_le hD t, E.a_pos t]

/-- `e_{t+1}` of the note. -/
noncomputable def eNext (hD : E.DivIO) (t : ℕ) : ℝ := if kk hD t = 0 then E.D (t + 1) else c hD (t + 1)

lemma c_eq (hD : E.DivIO) (t : ℕ) : c hD t = E.bnd t (eNext hD t) := by
  unfold eNext
  split_ifs with h
  · rw [c, h]; rfl
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [c, hk, c, kk_succ hD hk]; rfl

lemma eNext_pos (hD : E.DivIO) (t : ℕ) : 0 < eNext hD t := by
  unfold eNext
  split_ifs with h
  · have := Nat.find_spec (hD t)
    rw [← kk, h, add_zero] at this
    exact this
  · exact c_pos hD (t + 1)

lemma eNext_le (hD : E.DivIO) (t : ℕ) {P' : ℝ} (hP' : c hD (t + 1) ≤ P') :
    eNext hD t ≤ P' + E.D (t + 1) := by
  have := c_pos hD (t + 1)
  have := E.D_nonneg (t + 1)
  unfold eNext
  split_ifs <;> linarith

/-- If `P_{t+1} ∈ [c_{t+1}, a_{t+1}]` and `P_t ≥ 0` satisfies (4.1), then `P_t ≥ c_t`. -/
lemma c_le_of_foc (hD : E.DivIO) (t : ℕ) {P P' : ℝ} (hP'c : c hD (t + 1) ≤ P')
    (hP'a : P' ≤ E.a (t + 1)) (hP : 0 ≤ P) (hfoc : P = E.focRHS t P P') : c hD t ≤ P := by
  rw [c_eq]
  exact E.bnd_le_of_foc t (eNext_pos hD t) (eNext_le hD t hP'c) hP'a hP hfoc

lemma exists_foc_c (hD : E.DivIO) (t : ℕ) {P' : ℝ} (hP' : P' ∈ Icc (c hD (t + 1)) (E.a (t + 1))) :
    ∃ P ∈ Icc (c hD t) (E.a t), P = E.focRHS t P P' := by
  have hR : 0 < P' + E.D (t + 1) := by linarith [c_pos hD (t + 1), hP'.1, E.D_nonneg (t + 1)]
  obtain ⟨P, hP, hfoc⟩ := E.exists_foc t hR
  exact ⟨P, ⟨c_le_of_foc hD t hP'.1 hP'.2 hP.1 hfoc, hP.2⟩, hfoc⟩

/-! ## Truncation argument -/

/-- `∏_t [c_t, a_t]`. -/
def A (hD : E.DivIO) : Set (ℕ → ℝ) := univ.pi fun t => Icc (c hD t) (E.a t)

lemma isCompact_A (hD : E.DivIO) : IsCompact (A hD) := isCompact_univ_pi fun _ => isCompact_Icc

lemma isClosed_A (hD : E.DivIO) : IsClosed (A hD) := isClosed_set_pi fun _ _ => isClosed_Icc

/-- Price sequences in `∏ [c_t, a_t]` satisfying (4.1) at date `t`. -/
def F (hD : E.DivIO) (t : ℕ) : Set (ℕ → ℝ) :=
  A hD ∩ {P | P t = E.focRHS t (P t) (P (t + 1))}

lemma isClosed_F (hD : E.DivIO) (t : ℕ) : IsClosed (F hD t) := by
  have hM : ContinuousOn ((E.M t) ∘
      (fun P : ℕ → ℝ => (E.a t - P t, E.b (t + 1) + (P (t + 1) + E.D (t + 1))))) (A hD) := by
    refine (E.utility t).M_cont.comp (by fun_prop) fun P hP => ?_
    have h1 := hP t (mem_univ _)
    have h2 := hP (t + 1) (mem_univ _)
    exact mem_MDom (by linarith [h1.2])
      (by linarith [c_pos hD (t + 1), h2.1, E.b_nonneg (t + 1), E.D_nonneg (t + 1)])
  have hR : ContinuousOn (fun P : ℕ → ℝ => P (t + 1) + E.D (t + 1)) (A hD) := by
    fun_prop
  have hcont : ContinuousOn (fun P : ℕ → ℝ => (P t, E.focRHS t (P t) (P (t + 1)))) (A hD) :=
    (continuous_apply t).continuousOn.prodMk (ContinuousOn.inf (hM.mul hR) continuousOn_const)
  exact hcont.preimage_isClosed_of_isClosed (isClosed_A hD) isClosed_diagonal

/-- The set `𝒫_T` of `T`-equilibria in `∏ [c_t, a_t]`. -/
def PT (hD : E.DivIO) (T : ℕ) : Set (ℕ → ℝ) := A hD ∩ ⋂ (t : ℕ) (_ : t < T), F hD t

lemma isClosed_PT (hD : E.DivIO) (T : ℕ) : IsClosed (PT hD T) :=
  (isClosed_A hD).inter (isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_F hD t)

lemma PT_succ_subset (hD : E.DivIO) (T : ℕ) : PT hD (T + 1) ⊆ PT hD T := by
  intro P hP
  rw [PT, mem_inter_iff, mem_iInter₂] at hP ⊢
  exact ⟨hP.1, fun t ht => hP.2 t (by omega)⟩

/-- Backward induction: for every `s` and `n`, some `P ∈ ∏ [c_t, a_t]` satisfies (4.1) at all
dates `t ∈ [s, s + n)`. -/
lemma exists_trunc (hD : E.DivIO) (n : ℕ) : ∀ s, ∃ P ∈ A hD,
    ∀ t, s ≤ t → t < s + n → P t = E.focRHS t (P t) (P (t + 1)) := by
  induction n with
  | zero =>
    intro s
    exact ⟨E.a, fun t _ => ⟨c_le_a hD t, le_rfl⟩, fun t h1 h2 => by omega⟩
  | succ n ih =>
    intro s
    obtain ⟨P, hPA, hP⟩ := ih (s + 1)
    obtain ⟨Q, hQ, hfoc⟩ := exists_foc_c hD s (hPA (s + 1) (mem_univ _))
    refine ⟨Function.update P s Q, fun t _ => ?_, fun t h1 h2 => ?_⟩
    · rw [Function.update_apply]
      split_ifs with h
      · rw [h]; exact hQ
      · exact hPA t (mem_univ _)
    · have h3 : Function.update P s Q (t + 1) = P (t + 1) :=
        Function.update_of_ne (show t + 1 ≠ s by omega) _ _
      rw [h3]
      rcases eq_or_lt_of_le h1 with h | h
      · subst h
        rw [Function.update_self]
        exact hfoc
      · rw [Function.update_of_ne (show t ≠ s by omega)]
        exact hP t (by omega) (by omega)

lemma PT_nonempty (hD : E.DivIO) (T : ℕ) : (PT hD T).Nonempty := by
  obtain ⟨P, hPA, hP⟩ := exists_trunc hD T 0
  refine ⟨P, hPA, ?_⟩
  rw [mem_iInter₂]
  exact fun t ht => ⟨hPA, hP t (Nat.zero_le t) (by omega)⟩

/-- **Theorem 1 of HT** (existence of equilibrium), under Assumption 1 of HT, Assumption 1 of the
note, and `D_t > 0` infinitely often. The equilibrium prices satisfy `0 < P_t ≤ a_t` and the asset
pricing equation (4.1) of the note (eq. (8) of HT). -/
theorem exists_equilibrium (hD : ∀ N, ∃ t > N, 0 < E.D t) :
    ∃ P : ℕ → ℝ, E.IsEquilibrium P ∧
      ∀ t, 0 < P t ∧ P t ≤ E.a t ∧ P t = E.focRHS t (P t) (P (t + 1)) := by
  have hD' : E.DivIO := fun t => by
    obtain ⟨s, hs, hDs⟩ := hD t
    exact ⟨s - t - 1, by rw [show t + 1 + (s - t - 1) = s by omega]; exact hDs⟩
  have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (PT hD')
    (PT_succ_subset hD') (PT_nonempty hD')
    ((isCompact_A hD').of_isClosed_subset (isClosed_PT hD' 0) inter_subset_left)
    (isClosed_PT hD')
  obtain ⟨P, hP⟩ := hne
  rw [mem_iInter] at hP
  have hfoc : ∀ t, P ∈ A hD' ∧ P t = E.focRHS t (P t) (P (t + 1)) := fun t => by
    have := (hP (t + 1)).2
    rw [mem_iInter₂] at this
    exact this t (Nat.lt_succ_self t)
  have hA : ∀ t, P t ∈ Icc (c hD' t) (E.a t) := fun t => (hfoc 0).1 t (mem_univ _)
  refine ⟨P, fun t => ?_, fun t => ⟨(c_pos hD' t).trans_le (hA t).1, (hA t).2, (hfoc t).2⟩⟩
  have hc1 := c_pos hD' (t + 1)
  have hP1 := (hA (t + 1)).1
  have hDt := E.D_nonneg (t + 1)
  exact (isOptimal_one_iff (E.utility t) (E.a_pos t) ((c_pos hD' t).le.trans (hA t).1) (hA t).2
    (by linarith) (by linarith [E.b_nonneg (t + 1)])).2 (hfoc t).2

/-- Every equilibrium with prices in `[0, a_t]` satisfies the asset pricing equation (4.1)
(Lemma A1 of HT, as corrected by Lemma 4.1 of the note). -/
theorem foc_of_isEquilibrium {P : ℕ → ℝ} (hP : E.IsEquilibrium P) (t : ℕ) (hP0 : 0 ≤ P t)
    (hPa : P t ≤ E.a t) (hR : 0 ≤ P (t + 1) + E.D (t + 1))
    (hz : 0 < E.b (t + 1) + (P (t + 1) + E.D (t + 1))) :
    P t = E.focRHS t (P t) (P (t + 1)) :=
  (isOptimal_one_iff (E.utility t) (E.a_pos t) hP0 hPa hR hz).1 (hP t)

/-! ## Link to the reduced form of §5 of the note -/

/-- If the young of generation `t` buy the asset (`x = 1` is optimal) and `R = P' + D' > 0`,
then `0 < P ≤ a`. -/
lemma pos_of_isOptimal {U M : ℝ × ℝ → ℝ} {a b' P R : ℝ} (hU : IsUtility U M) (ha : 0 < a)
    (hb : 0 ≤ b') (hR : 0 < R) (hopt : IsOptimal U a b' P R 1) : 0 < P ∧ P ≤ a := by
  have hPa : P ≤ a := by have := hopt.1.1; simp only [bundle, mul_one, mem_Ici] at this; linarith
  refine ⟨?_, hPa⟩
  rcases eq_or_lt_of_le hPa with h | h
  · rw [h]; exact ha
  have hz : 0 < b' + R := by linarith
  have hfoc := foc_of_isOptimal hU h hz hopt
  have hq : (a - P, b' + R) ∈ Qpos := mem_Qpos (by linarith) hz
  have hM : 0 < M (a - P, b' + R) := by
    rw [hU.M_eq _ hq]; exact div_pos (hU.Uz_pos _ hq) (hU.Uy_pos _ hq)
  rw [hfoc]; exact mul_pos hM hR

/-- With `D_t > 0` infinitely often, every equilibrium with nonnegative prices has
`0 < P_t ≤ a_t` (the remark after Lemma 1 of HT). -/
lemma isEquilibrium_pos (hD : ∀ N, ∃ t > N, 0 < E.D t) {P : ℕ → ℝ} (hP : E.IsEquilibrium P)
    (hP0 : ∀ t, 0 ≤ P t) (t : ℕ) : 0 < P t ∧ P t ≤ E.a t := by
  have key : ∀ t, 0 < P (t + 1) + E.D (t + 1) → 0 < P t ∧ P t ≤ E.a t := fun t hR =>
    pos_of_isOptimal (E.utility t) (E.a_pos t) (E.b_nonneg (t + 1)) hR (hP t)
  obtain ⟨s, hs, hDs⟩ := hD t
  have : ∀ n t, t + 1 + n = s → 0 < P t ∧ P t ≤ E.a t := by
    intro n
    induction n with
    | zero =>
      intro t h
      apply key
      rw [show t + 1 = s by omega]
      linarith [hP0 s]
    | succ n ih =>
      intro t h
      apply key
      linarith [(ih (t + 1) (by omega)).1, E.D_nonneg (t + 1)]
  exact this (s - t - 1) t (by omega)

/-- The forward rate functions `f_t(y, z) = 1 / M_t(a_t y, a_t z)` of eq. (17) of HT. Where
`M_t` is not positive (outside its domain), `f_t` is set to `0`; this does not matter. -/
noncomputable def toOLG : OLGEconomy where
  a := E.a
  b := E.b
  D := E.D
  f t x := (max (E.M t (E.a t * x.1, E.a t * x.2)) 0)⁻¹
  a_pos := E.a_pos
  b_nonneg := E.b_nonneg
  D_nonneg := E.D_nonneg
  f_nonneg _ _ _ := inv_nonneg.2 (le_max_right _ _)

/-- Equilibrium prices of the economy with utility functions satisfy the reduced-form pricing
equation (14) of HT. -/
theorem isPricePath_of_isEquilibrium (hD : ∀ N, ∃ t > N, 0 < E.D t) {P : ℕ → ℝ}
    (hP : E.IsEquilibrium P) (hP0 : ∀ t, 0 ≤ P t) : E.toOLG.IsPricePath P := by
  intro t
  have hpos := E.isEquilibrium_pos hD hP hP0
  refine ⟨hP0 t, (hpos t).2, fun hlt => ?_⟩
  change P t < E.a t at hlt
  have ha := E.a_pos t
  have hR : 0 < P (t + 1) + E.D (t + 1) := by
    linarith [(hpos (t + 1)).1, E.D_nonneg (t + 1)]
  have hz : 0 < E.b (t + 1) + (P (t + 1) + E.D (t + 1)) := by linarith [E.b_nonneg (t + 1)]
  have hfoc := foc_of_isOptimal (E.utility t) hlt hz (hP t)
  have hq : (E.a t - P t, E.b (t + 1) + (P (t + 1) + E.D (t + 1))) ∈ Qpos :=
    mem_Qpos (by linarith) hz
  have hM : 0 < E.M t (E.a t - P t, E.b (t + 1) + (P (t + 1) + E.D (t + 1))) := by
    rw [(E.utility t).M_eq _ hq]
    exact div_pos ((E.utility t).Uz_pos _ hq) ((E.utility t).Uy_pos _ hq)
  show (max (E.M t (E.a t * ((E.a t - P t) / E.a t),
    E.a t * ((E.b (t + 1) + P (t + 1) + E.D (t + 1)) / E.a t))) 0)⁻¹ * P t = _
  rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ ha.ne', add_assoc, max_eq_left hM.le]
  set m := E.M t (E.a t - P t, E.b (t + 1) + (P (t + 1) + E.D (t + 1))) with hm
  rw [hfoc, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
  rfl

/-- **Theorem 2 of the note for the economy with utility functions.** Under Assumption 2 of the
note for the forward rates `f_t = 1 / M_t(a_t ·, a_t ·)` and `R < G_d < G̲`, every equilibrium
with nonnegative prices is asymptotically bubbly, with a uniform bound `P_t ≥ ε a_t`. Together
with `exists_equilibrium`, the statement is not vacuous. -/
theorem bubble_necessity (hA : E.toOLG.Assumption) (hR : E.toOLG.autarkyRate < Gd E.D)
    (hG : Gd E.D < E.toOLG.lowerGrowth) :
    ∃ ε > 0, ∃ T, ∀ P, E.IsEquilibrium P → (∀ t, 0 ≤ P t) →
      (∀ t ≥ T, ε * E.a t ≤ P t) ∧ IsAsymptoticallyBubbly E.a E.D P := by
  -- `D_t > 0` infinitely often, since `G_d > R ≥ 0`
  have hR0 : (0 : EReal) ≤ E.toOLG.autarkyRate := by
    apply le_limsup_of_frequently_le _ (by isBoundedDefault)
    exact Frequently.of_forall fun t => EReal.coe_nonneg.2 (E.toOLG.f_nonneg t _
      ⟨show (0 : ℝ) < 1 from one_pos,
        show (0 : ℝ) ≤ _ from mul_nonneg (E.toOLG.G_pos t).le (E.toOLG.w_nonneg _)⟩)
  have hD : ∀ N, ∃ t > N, 0 < E.D t := by
    intro N
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc0, hcG⟩ := EReal.exists_between_coe_real (hR0.trans_lt hR)
    have hc : 0 < c := EReal.coe_lt_coe_iff.1 hc0
    have : Gd E.D ≤ c := Gd_le_of_le_pow E.D_nonneg hc (C := 0) (eventually_atTop.2
      ⟨N + 1, fun t ht => by rw [zero_mul]; exact hcon t (by omega)⟩)
    exact absurd hcG (not_lt.2 this)
  obtain ⟨ε, hε, T, hP⟩ := E.toOLG.bubble_necessity hA hR hG
  exact ⟨ε, hε, T, fun P hPe hP0 => hP P (E.isPricePath_of_isEquilibrium hD hPe hP0)⟩

end UtilityOLG

end BubbleNecessity
