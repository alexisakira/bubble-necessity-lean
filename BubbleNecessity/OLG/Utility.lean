import BubbleNecessity.OLG.Necessity

/-!
# Optimality of the young (Lemma 4.1 of the note)

A young agent with endowments `(a, b')` buys `x` shares at price `P`. Each share pays
`R = P' + D'` next period, so consumption is `(a - P x, b' + R x)` (budget constraint (10) of
HT). With `z' = b' + R > 0`, Lemma 4.1 of the note states that `x = 1` solves the problem
(A1) of HT if and only if `P = min{M(a - P, z') R, a}`, eq. (4.1) of the note.

Utility (`IsUtility U M`): Assumption 1 of HT (continuous and quasi-concave on `ℝ₊²`,
differentiable on `ℝ₊₊²` with positive partial derivatives) and Assumption 1 of the note (the
marginal rate of substitution `M = U_z / U_y` extends to a continuous function
`[0, ∞) × (0, ∞) → [0, ∞)`). HT assumes continuous differentiability; differentiability
suffices.

Main results:
* `QuasiconcaveOn.hasFDerivAt_nonneg`: if `U` is quasi-concave and differentiable at `c`, then
  `U(c') ≥ U(c)` implies `∇U(c) · (c' - c) ≥ 0`.
* `isOptimal_one_iff`: Lemma 4.1 of the note.
-/

open Set Filter Topology

namespace BubbleNecessity

/-- **Gradient inequality for quasi-concave functions.** If `U` is quasi-concave on `s` and
differentiable at `c ∈ s`, then `U(c') ≥ U(c)` with `c' ∈ s` implies `U'(c' - c) ≥ 0`. -/
lemma QuasiconcaveOn.hasFDerivAt_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {U : E → ℝ} (hqc : QuasiconcaveOn ℝ s U) {c c' : E} (hc : c ∈ s) (hc' : c' ∈ s)
    (hle : U c ≤ U c') {U' : E →L[ℝ] ℝ} (hU : HasFDerivAt U U' c) : 0 ≤ U' (c' - c) := by
  have hS : Convex ℝ {x ∈ s | U c ≤ U x} := hqc (U c)
  have hmin : IsLocalMinOn U {x ∈ s | U c ≤ U x} c :=
    IsMinOn.isLocalMinOn (isMinOn_iff.2 fun x hx => hx.2)
  exact hmin.hasFDerivWithinAt_nonneg hU.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (hS.segment_subset ⟨hc, le_rfl⟩ ⟨hc', hle⟩))

/-- A linear functional on `ℝ²` in terms of its partial derivatives. -/
lemma clm_prod_apply (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) :
    L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
  have : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The closed quadrant `ℝ₊²`. -/
abbrev Q : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0

/-- The open quadrant `ℝ₊₊²`. -/
abbrev Qpos : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

lemma Qpos_subset_Q : Qpos ⊆ Q := prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self

lemma mem_Q {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : (y, z) ∈ Q := ⟨hy, hz⟩

lemma mem_Qpos {y z : ℝ} (hy : 0 < y) (hz : 0 < z) : (y, z) ∈ Qpos := ⟨hy, hz⟩

lemma mem_MDom {y z : ℝ} (hy : 0 ≤ y) (hz : 0 < z) : (y, z) ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
  ⟨hy, hz⟩

/-- Assumption 1 of HT and Assumption 1 of the note, for one generation. `M` is the marginal
rate of substitution `U_z / U_y`, extended to `[0, ∞) × (0, ∞)`. -/
structure IsUtility (U M : ℝ × ℝ → ℝ) : Prop where
  cont : ContinuousOn U Q
  qc : QuasiconcaveOn ℝ Q U
  diff : ∀ c ∈ Qpos, DifferentiableAt ℝ U c
  Uy_pos : ∀ c ∈ Qpos, 0 < fderiv ℝ U c (1, 0)
  Uz_pos : ∀ c ∈ Qpos, 0 < fderiv ℝ U c (0, 1)
  M_eq : ∀ c ∈ Qpos, M c = fderiv ℝ U c (0, 1) / fderiv ℝ U c (1, 0)
  M_cont : ContinuousOn M (Ici 0 ×ˢ Ioi 0)
  M_nonneg : ∀ c ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ), 0 ≤ M c

/-- Consumption `(a - P x, b' + R x)` of a young agent who buys `x` shares. -/
def bundle (a b' P R x : ℝ) : ℝ × ℝ := (a - P * x, b' + R * x)

/-- `x` solves the problem (A1) of HT: it is feasible, and no feasible `x'` is better. -/
def IsOptimal (U : ℝ × ℝ → ℝ) (a b' P R x : ℝ) : Prop :=
  bundle a b' P R x ∈ Q ∧ ∀ x', bundle a b' P R x' ∈ Q → U (bundle a b' P R x') ≤ U (bundle a b' P R x)

lemma hasDerivAt_bundle (a b' P R x : ℝ) : HasDerivAt (bundle a b' P R) (-P, R) x := by
  have h1 : HasDerivAt (fun x : ℝ => a - P * x) (-P) x := by
    simpa using ((hasDerivAt_id x).const_mul P).const_sub a
  have h2 : HasDerivAt (fun x : ℝ => b' + R * x) R x := by
    simpa using ((hasDerivAt_id x).const_mul R).const_add b'
  exact h1.prodMk h2

lemma continuous_bundle (a b' P R : ℝ) : Continuous (bundle a b' P R) := by
  unfold bundle; fun_prop

variable {U M : ℝ × ℝ → ℝ} {a b' P R : ℝ}

lemma bundle_one : bundle a b' P R 1 = (a - P, b' + R) := by simp [bundle]

/-! ## Interior case `0 < P < a` -/

/-- Necessity of the first-order condition when `0 < P < a`. -/
lemma foc_of_isOptimal (hU : IsUtility U M) (hPa : P < a) (hz : 0 < b' + R)
    (hopt : IsOptimal U a b' P R 1) : P = M (a - P, b' + R) * R := by
  have hcint : bundle a b' P R 1 ∈ Qpos := by rw [bundle_one]; exact ⟨sub_pos.2 hPa, hz⟩
  have hd := (hU.diff _ hcint).hasFDerivAt
  have hev : ∀ᶠ x in 𝓝 (1 : ℝ), bundle a b' P R x ∈ Q := by
    have hopen : IsOpen Qpos := isOpen_Ioi.prod isOpen_Ioi
    filter_upwards [(continuous_bundle a b' P R).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hcint)] with x hx using Qpos_subset_Q hx
  have hmax : IsLocalMax (U ∘ bundle a b' P R) 1 := hev.mono fun x hx => hopt.2 x hx
  have h0 := hmax.hasDerivAt_eq_zero (hd.comp_hasDerivAt 1 (hasDerivAt_bundle a b' P R 1))
  rw [clm_prod_apply] at h0
  rw [bundle_one] at hd h0 hcint
  have hy := hU.Uy_pos _ hcint
  rw [hU.M_eq _ hcint]
  field_simp
  simp only at h0
  linarith

/-- Sufficiency of the first-order condition when `0 < P < a`. -/
lemma isOptimal_of_foc (hU : IsUtility U M) (hPa : P < a) (hz : 0 < b' + R)
    (hfoc : P = M (a - P, b' + R) * R) : IsOptimal U a b' P R 1 := by
  have hcint : (a - P, b' + R) ∈ Qpos := ⟨sub_pos.2 hPa, hz⟩
  refine ⟨by rw [bundle_one]; exact Qpos_subset_Q hcint, fun x hx => ?_⟩
  rw [bundle_one]
  by_contra hlt
  push Not at hlt
  set L := fderiv ℝ U (a - P, b' + R) with hL
  have hd : HasFDerivAt U L (a - P, b' + R) := (hU.diff _ hcint).hasFDerivAt
  have hLy := hU.Uy_pos _ hcint
  have hLz := hU.Uz_pos _ hcint
  have hfoc' : P * L (1, 0) = R * L (0, 1) := by
    have h := hfoc
    rw [hU.M_eq _ hcint, div_mul_eq_mul_div, eq_div_iff hLy.ne'] at h
    rw [hL]
    linarith
  -- the path `p λ = (1 - λ) c* + λ c - (1 - λ) m/2 (1, 1)`
  set m := min (a - P) (b' + R) with hm
  have hm0 : 0 < m := lt_min (sub_pos.2 hPa) hz
  have hm1 : m ≤ a - P := min_le_left _ _
  have hm2 : m ≤ b' + R := min_le_right _ _
  set p : ℝ → ℝ × ℝ := fun l => ((1 - l) * (a - P) + l * (a - P * x) - (1 - l) * m / 2,
    (1 - l) * (b' + R) + l * (b' + R * x) - (1 - l) * m / 2) with hp
  have hx1 : 0 ≤ a - P * x := hx.1
  have hx2 : 0 ≤ b' + R * x := hx.2
  have hpQ : ∀ l ∈ Icc (0 : ℝ) 1, p l ∈ Q := by
    intro l hl
    have h1 : 0 ≤ 1 - l := by linarith [hl.2]
    constructor
    · show 0 ≤ (1 - l) * (a - P) + l * (a - P * x) - (1 - l) * m / 2
      nlinarith [mul_nonneg h1 hm0.le, mul_nonneg hl.1 hx1, mul_le_mul_of_nonneg_left hm1 h1]
    · show 0 ≤ (1 - l) * (b' + R) + l * (b' + R * x) - (1 - l) * m / 2
      nlinarith [mul_nonneg h1 hm0.le, mul_nonneg hl.1 hx2, mul_le_mul_of_nonneg_left hm2 h1]
  have hp1 : p 1 = bundle a b' P R x := by simp [hp, bundle]
  have hpc : ContinuousOn (U ∘ p) (Icc 0 1) :=
    hU.cont.comp (by rw [hp]; fun_prop) hpQ
  have ht : Tendsto (U ∘ p) (𝓝[<] 1) (𝓝 (U (bundle a b' P R x))) := by
    rw [← nhdsWithin_Ico_eq_nhdsLT (show (0 : ℝ) < 1 from one_pos), ← hp1]
    exact ((hpc 1 ⟨zero_le_one, le_rfl⟩).mono Ico_subset_Icc_self).tendsto
  obtain ⟨l, hl1, hl2⟩ := ((ht.eventually (lt_mem_nhds hlt)).and
    (Ico_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos))).exists
  have hfact := QuasiconcaveOn.hasFDerivAt_nonneg hU.qc (Qpos_subset_Q hcint)
    (hpQ l ⟨hl2.1, hl2.2.le⟩) (le_of_lt hl1) hd
  rw [clm_prod_apply] at hfact
  simp only [hp, Prod.fst_sub, Prod.snd_sub] at hfact
  have h1l : 0 < 1 - l := by linarith [hl2.2]
  -- `L(p λ - c*) = -τ (U_y + U_z) < 0`
  have : ((1 - l) * (a - P) + l * (a - P * x) - (1 - l) * m / 2 - (a - P)) * L (1, 0) +
      ((1 - l) * (b' + R) + l * (b' + R * x) - (1 - l) * m / 2 - (b' + R)) * L (0, 1) =
      l * (x - 1) * (R * L (0, 1) - P * L (1, 0)) - (1 - l) * m / 2 * (L (1, 0) + L (0, 1)) := by
    ring
  rw [this, ← hfoc', sub_self, mul_zero, zero_sub] at hfact
  have : 0 < (1 - l) * m / 2 * (L (1, 0) + L (0, 1)) := by positivity
  linarith

/-! ## Boundary case `P = 0` -/

lemma isOptimal_zero_iff (hU : IsUtility U M) (ha : 0 < a) (hR : 0 ≤ R) (hz : 0 < b' + R) :
    IsOptimal U a b' 0 R 1 ↔ (0 : ℝ) = min (M (a - 0, b' + R) * R) a := by
  have hcint : (a - 0, b' + R) ∈ Qpos := ⟨by simpa using ha, hz⟩
  have hM : 0 < M (a - 0, b' + R) := by
    rw [hU.M_eq _ hcint]; exact div_pos (hU.Uz_pos _ hcint) (hU.Uy_pos _ hcint)
  constructor
  · intro hopt
    -- if `R > 0`, buying two shares is strictly better
    have hR0 : R = 0 := by
      by_contra hne
      have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hne)
      have h2 : bundle a b' 0 R 2 ∈ Q := ⟨by simp [bundle, ha.le], by simp [bundle]; linarith⟩
      have hle := hopt.2 2 h2
      -- `z ↦ U(a, z)` is strictly increasing on `(0, ∞)`
      have hmono : StrictMonoOn (fun z => U (a, z)) (Ioi 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
        · exact hU.cont.comp (by fun_prop) fun z hz => mem_Q ha.le (le_of_lt (mem_Ioi.1 hz))
        · intro z hz
          rw [interior_Ioi] at hz
          have hcz : (a, z) ∈ Qpos := ⟨ha, hz⟩
          have hline : HasDerivAt (fun z : ℝ => (a, z)) ((0 : ℝ), (1 : ℝ)) z :=
            (hasDerivAt_const z a).prodMk (hasDerivAt_id z)
          have h := ((hU.diff _ hcz).hasFDerivAt.comp_hasDerivAt z hline).deriv
          simp only [Function.comp_def] at h
          rw [h]
          exact hU.Uz_pos _ hcz
      have hlt := hmono (show b' + R ∈ Ioi 0 from hz) (show b' + R * 2 ∈ Ioi 0 by
        simp only [mem_Ioi]; linarith) (by linarith)
      simp only [bundle, zero_mul, sub_zero, mul_one] at hle
      linarith
    rw [hR0, mul_zero, min_eq_left ha.le]
  · intro h
    have hR0 : R = 0 := by
      rcases min_choice (M (a - 0, b' + R) * R) a with hmin | hmin
      · rw [hmin] at h
        rcases mul_eq_zero.1 h.symm with h' | h'
        · exact absurd h' hM.ne'
        · exact h'
      · rw [hmin] at h; exact absurd h ha.ne
    subst hR0
    refine ⟨⟨by simp [bundle, ha.le], by simp [bundle]; linarith⟩, fun x _ => ?_⟩
    simp [bundle]

/-! ## Boundary case `P = a` -/

/-- Consumption when the young buy `1 - s` shares at `P = a`: `(s a, z' - R s)`. -/
lemma bundle_P_eq_a (s : ℝ) : bundle a b' a R (1 - s) = (a * s, b' + R - R * s) := by
  simp only [bundle]; ext <;> ring

lemma isOptimal_a_iff (hU : IsUtility U M) (ha : 0 < a) (hR : 0 ≤ R) (hz : 0 < b' + R) :
    IsOptimal U a b' a R 1 ↔ a = min (M (a - a, b' + R) * R) a := by
  set c : ℝ → ℝ × ℝ := fun s => bundle a b' a R (1 - s) with hc
  have hc_eq : ∀ s, c s = (a * s, b' + R - R * s) := fun s => bundle_P_eq_a s
  have hc0 : c 0 = (0, b' + R) := by rw [hc_eq]; simp
  have hc1 : bundle a b' a R 1 = c 0 := by rw [hc]; simp
  have hM0 := hU.M_nonneg (0, b' + R) (mem_MDom le_rfl hz)
  have hsub : a - a = 0 := sub_self a
  rw [hsub]
  have hccont : Continuous c := by rw [hc]; exact (continuous_bundle a b' a R).comp (by fun_prop)
  -- `c s → (0, z')` within the domain of `M`, so `M(c(s)) → M(0, z')`
  have hcM : Tendsto (fun s => M (c s)) (𝓝[>] 0) (𝓝 (M (0, b' + R))) := by
    have h1 : Tendsto c (𝓝[>] 0) (𝓝[Ici 0 ×ˢ Ioi 0] (0, b' + R)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hc0]; exact hccont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · have hz' : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < b' + R - R * s :=
          (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually
            (lt_mem_nhds (by simpa using hz))
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hz'] with s hs hs'
        rw [hc_eq]
        exact ⟨mul_nonneg ha.le (le_of_lt hs), hs'⟩
    exact (hU.M_cont _ (mem_MDom le_rfl hz)).tendsto.comp h1
  -- `c(s)` is interior for small `s > 0`
  have hcint : ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ Qpos := by
    have hz' : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < b' + R - R * s :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually
        (lt_mem_nhds (by simpa using hz))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hz'] with s hs hs'
    rw [hc_eq]
    exact ⟨mul_pos ha hs, hs'⟩
  constructor
  · -- necessity: if `μ = M(0, z') R < a`, selling a little of the asset is strictly better
    intro hopt
    by_contra hne
    have hμ : M (0, b' + R) * R < a := by
      rcases min_choice (M (0, b' + R) * R) a with hmin | hmin
      · rw [hmin] at hne
        exact lt_of_le_of_ne (by
          have := min_le_right (M (0, b' + R) * R) a; rwa [hmin] at this) (Ne.symm hne)
      · exact absurd hmin.symm hne
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ Qpos ∧ R * M (c s) < a :=
      hcint.and ((hcM.const_mul R).eventually (gt_mem_nhds (by linarith)))
    obtain ⟨s0, hs0, hsub0⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
    have hs0' : (0 : ℝ) < s0 := hs0
    have hQ : ∀ s ∈ Icc (0 : ℝ) s0, c s ∈ Q := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with h | h
      · rw [← h, hc0]; exact mem_Q le_rfl (le_of_lt hz)
      · exact Qpos_subset_Q (hsub0 ⟨h, hs.2⟩).1
    have hmono : StrictMonoOn (U ∘ c) (Icc 0 s0) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 s0) (hU.cont.comp hccont.continuousOn hQ)
      intro s hs
      rw [interior_Icc] at hs
      obtain ⟨hsint, hsM⟩ := hsub0 ⟨hs.1, hs.2.le⟩
      have hline : HasDerivAt c (a, -R) s := by
        rw [show c = fun s => (a * s, b' + R - R * s) from funext hc_eq]
        have h1 : HasDerivAt (fun s : ℝ => a * s) a s := by
          simpa using (hasDerivAt_id s).const_mul a
        have h2 : HasDerivAt (fun s : ℝ => b' + R - R * s) (-R) s := by
          simpa using ((hasDerivAt_id s).const_mul R).const_sub (b' + R)
        exact h1.prodMk h2
      rw [((hU.diff _ hsint).hasFDerivAt.comp_hasDerivAt s hline).deriv, clm_prod_apply]
      have hy := hU.Uy_pos _ hsint
      rw [hU.M_eq _ hsint] at hsM
      simp only
      rw [mul_div_assoc', div_lt_iff₀ hy] at hsM
      linarith
    have hlt := hmono ⟨le_rfl, hs0'.le⟩ ⟨hs0'.le, le_rfl⟩ hs0'
    have hle := hopt.2 (1 - s0) (hQ s0 ⟨hs0'.le, le_rfl⟩)
    simp only [Function.comp, ← hc1] at hlt
    exact absurd hle (not_le.2 hlt)
  · -- sufficiency
    intro h
    have hμ : a ≤ M (0, b' + R) * R := by
      have := min_le_left (M (0, b' + R) * R) a; rw [← h] at this; exact this
    refine ⟨by rw [hc1, hc0]; exact mem_Q le_rfl (le_of_lt hz), fun x hx => ?_⟩
    by_contra hlt
    push Not at hlt
    rw [hc1] at hlt
    -- `x = 1 - s₁` with `s₁ > 0`
    set s1 := 1 - x with hs1
    have hxs : x = 1 - s1 := by rw [hs1]; ring
    have hx' : c s1 ∈ Q := by
      show bundle a b' a R (1 - s1) ∈ Q
      rw [show 1 - s1 = x by rw [hs1]; ring]
      exact hx
    have hs1pos : 0 < s1 := by
      rcases lt_trichotomy s1 0 with h' | h' | h'
      · have := hx'.1; rw [hc_eq] at this; simp only [mem_Ici] at this; nlinarith
      · rw [hxs, h', sub_zero, hc1] at hlt; exact absurd hlt (lt_irrefl _)
      · exact h'
    rw [hxs] at hlt
    have hz1 : 0 ≤ b' + R - R * s1 := by have := hx'.2; rw [hc_eq] at this; exact this
    -- `c s ∈ ℝ₊₊²` for `0 < s < s₁`
    have hint : ∀ s ∈ Ioo 0 s1, c s ∈ Qpos := by
      intro s hs
      rw [hc_eq]
      refine mem_Qpos (mul_pos ha hs.1) ?_
      have : b' + R - R * s = (1 - s / s1) * (b' + R) + s / s1 * (b' + R - R * s1) := by
        field_simp; ring
      rw [this]
      have h1 : 0 < 1 - s / s1 := by rw [sub_pos, div_lt_one hs1pos]; exact hs.2
      have h2 : 0 ≤ s / s1 := div_nonneg hs.1.le hs1pos.le
      positivity
    have hQ : ∀ s ∈ Icc (0 : ℝ) s1, c s ∈ Q := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with h' | h'
      · rw [← h', hc0]; exact mem_Q le_rfl (le_of_lt hz)
      rcases eq_or_lt_of_le hs.2 with h'' | h''
      · rw [h'']; exact hx'
      exact Qpos_subset_Q (hint s ⟨h', h''⟩)
    have hUc : ContinuousOn (U ∘ c) (Icc 0 s1) := hU.cont.comp hccont.continuousOn hQ
    -- Step 1: `s₂ ∈ (0, s₁)` with `U(c(s₂)) > U(c(0))`
    have ht1 : Tendsto (U ∘ c) (𝓝[<] s1) (𝓝 (U (c s1))) := by
      rw [← nhdsWithin_Ico_eq_nhdsLT hs1pos]
      exact ((hUc s1 ⟨hs1pos.le, le_rfl⟩).mono Ico_subset_Icc_self).tendsto
    obtain ⟨s2, hs2U, hs2⟩ := ((ht1.eventually (lt_mem_nhds hlt)).and
      (Ioo_mem_nhdsLT hs1pos)).exists
    have hs2int := hint s2 hs2
    -- Step 2: `τ > 0` with `c₁ = c(s₂) - (0, τ) ∈ ℝ₊₊²` and `U(c₁) > U(c(0))`
    have hUat : ContinuousAt U (c s2) :=
      hU.cont.continuousAt (mem_of_superset ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hs2int)
        Qpos_subset_Q)
    have hτ : ∀ᶠ τ in 𝓝 (0 : ℝ), U (c 0) < U ((c s2).1, (c s2).2 - τ) ∧ 0 < (c s2).2 - τ := by
      have hg : Tendsto (fun τ : ℝ => ((c s2).1, (c s2).2 - τ)) (𝓝 0) (𝓝 (c s2)) := by
        have : Continuous (fun τ : ℝ => ((c s2).1, (c s2).2 - τ)) := by fun_prop
        simpa using this.tendsto 0
      refine ((hUat.tendsto.comp hg).eventually (lt_mem_nhds hs2U)).and ?_
      have : Continuous (fun τ : ℝ => (c s2).2 - τ) := by fun_prop
      exact this.continuousAt.eventually (lt_mem_nhds (by simpa using hs2int.2))
    have hτ' : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (U (c 0) < U ((c s2).1, (c s2).2 - τ) ∧
        0 < (c s2).2 - τ) ∧ τ ∈ Ioi 0 :=
      (hτ.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨τ, ⟨hτU, hτz⟩, hτ0⟩ := hτ'.exists
    have hτ0' : (0 : ℝ) < τ := hτ0
    set c1 : ℝ × ℝ := ((c s2).1, (c s2).2 - τ) with hc1def
    have hc1Q : c1 ∈ Q := mem_Q (mem_Ioi.1 hs2int.1).le hτz.le
    -- Step 3: the gradient inequality at `c(s)` for small `s > 0`
    have ht0 : Tendsto (U ∘ c) (𝓝[>] 0) (𝓝 (U (c 0))) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hs1pos]
      exact ((hUc 0 ⟨le_rfl, hs1pos.le⟩).mono Ioo_subset_Icc_self).tendsto
    have hineq : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        0 ≤ (s2 - s) * a + (-(R * (s2 - s)) - τ) * M (c s) := by
      filter_upwards [hcint, ht0.eventually (gt_mem_nhds hτU)] with s hs hsU
      have hd := (hU.diff _ hs).hasFDerivAt
      have hfact := QuasiconcaveOn.hasFDerivAt_nonneg hU.qc (Qpos_subset_Q hs) hc1Q (le_of_lt hsU) hd
      rw [clm_prod_apply] at hfact
      have hy := hU.Uy_pos _ hs
      have hv1 : (c1 - c s).1 = (s2 - s) * a := by
        simp only [hc1def, Prod.fst_sub, hc_eq]; ring
      have hv2 : (c1 - c s).2 = -(R * (s2 - s)) - τ := by
        simp only [hc1def, Prod.snd_sub, hc_eq]; ring
      rw [hv1, hv2] at hfact
      rw [hU.M_eq _ hs, mul_div_assoc', add_div' _ _ _ hy.ne']
      exact div_nonneg hfact hy.le
    -- Step 4: letting `s → 0` gives `s₂ a - (R s₂ + τ) M(0, z') ≥ 0`, a contradiction
    have hlim : Tendsto (fun s => (s2 - s) * a + (-(R * (s2 - s)) - τ) * M (c s)) (𝓝[>] 0)
        (𝓝 ((s2 - 0) * a + (-(R * (s2 - 0)) - τ) * M (0, b' + R))) := by
      have h1 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.tendsto 0)
      exact (((tendsto_const_nhds.sub h1).mul tendsto_const_nhds).add
        ((((tendsto_const_nhds.sub h1).const_mul R).neg.sub tendsto_const_nhds).mul hcM))
    have hge := ge_of_tendsto hlim hineq
    simp only [sub_zero] at hge
    have hτM : τ * M (0, b' + R) ≤ 0 := by nlinarith
    have hM0' : M (0, b' + R) = 0 := by
      rcases eq_or_lt_of_le hM0 with h' | h'
      · exact h'.symm
      · nlinarith
    rw [hM0', zero_mul] at hμ
    linarith

/-! ## Lemma 4.1 -/

/-- **Lemma 4.1 of the note.** Let `a > 0`, `P ∈ [0, a]`, `R = P' + D' ≥ 0`, and
`z' = b' + R > 0`. Then `x = 1` solves the problem of the young if and only if
`P = min{M(a - P, z') R, a}`. -/
theorem isOptimal_one_iff (hU : IsUtility U M) (ha : 0 < a) (hP0 : 0 ≤ P) (hPa : P ≤ a)
    (hR : 0 ≤ R) (hz : 0 < b' + R) :
    IsOptimal U a b' P R 1 ↔ P = min (M (a - P, b' + R) * R) a := by
  rcases eq_or_lt_of_le hP0 with h0 | h0
  · subst h0; exact isOptimal_zero_iff hU ha hR hz
  rcases eq_or_lt_of_le hPa with h1 | h1
  · subst h1; exact isOptimal_a_iff hU ha hR hz
  constructor
  · intro hopt
    have := foc_of_isOptimal hU h1 hz hopt
    rw [min_eq_left (by rw [← this]; exact h1.le)]
    exact this
  · intro h
    apply isOptimal_of_foc hU h1 hz
    rcases min_choice (M (a - P, b' + R) * R) a with hmin | hmin
    · rwa [hmin] at h
    · rw [hmin] at h; exact absurd h h1.ne

end BubbleNecessity
