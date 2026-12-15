import BubbleNecessity.OLG.Model

/-!
# Bubble necessity in the OLG model

Note, §5: Lemma 5.1 (`lem:lowrate`) and Theorem 2 (`thm:OLG`), and Theorem 2 of HT as a
special case.

Main results:
* `OLGEconomy.low_rate`: near autarky, the interest rate is at most the autarky rate plus `η`.
* `OLGEconomy.bubble_necessity`: if `R < G_d < G̲`, there are `ε > 0` and `T` such that every
  equilibrium has `P_t / a_t ≥ ε` for `t ≥ T`, and every equilibrium is bubbly.
* `OLGEconomy.HT_theorem_2`: Theorem 2 of HT (Assumptions 2 and 3 of HT, `f(1, Gw) < G_d < G`).
-/

open Set Filter Topology

namespace BubbleNecessity

namespace OLGEconomy

variable (E : OLGEconomy)

/-- **Lemma 5.1 of the note.** For every `η > 0` there are `ε ∈ (0, 1/2)` and `T` such that in
every equilibrium, `t ≥ T` and `P_t / a_t < ε` imply `R_t ≤ f_t(1, G_t w_{t+1}) + η`
(stated as `P_{t+1} + D_{t+1} ≤ (f_t(1, G_t w_{t+1}) + η) P_t`). -/
theorem low_rate (hA : E.Assumption) (hG : Gd E.D < E.lowerGrowth) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ε < 1 / 2 ∧ ∃ T, ∀ P, E.IsPricePath P → ∀ t ≥ T, P t < ε * E.a t →
      P (t + 1) + E.D (t + 1) ≤ (E.f t (1, E.G t * E.w (t + 1)) + η) * P t := by
  obtain ⟨Gb, hGb⟩ := hA.G_bdd
  obtain ⟨wb, hwb⟩ := hA.w_bdd
  have hGb' : ∀ t, E.G t ≤ Gb := fun t => hGb ⟨t, rfl⟩
  have hwb' : ∀ t, E.w t ≤ wb := fun t => hwb ⟨t, rfl⟩
  have hGb0 : 0 < Gb := (E.G_pos 0).trans_le (hGb' 0)
  -- `D_{t+1} ≤ a_{t+1}` for large `t`
  obtain ⟨T1, hT1⟩ := eventually_atTop.1
    ((E.summable_D_div_a hG).tendsto_atTop_zero.eventually (gt_mem_nhds one_pos))
  -- the compact set `K = [1/2, 1] × [0, Ḡ (w̄ + 2)]`
  set K : Set (ℝ × ℝ) := Icc (1 / 2) 1 ×ˢ Icc 0 (Gb * (wb + 2)) with hK
  have hKdom : K ⊆ dom := fun x hx => ⟨lt_of_lt_of_le (by norm_num) hx.1.1, hx.2.1⟩
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨r, T2, hr⟩ := hA.f_bdd K hKdom hKc
  obtain ⟨δ, hδ, T3, hδT⟩ := hA.f_equicont K hKdom hKc η hη
  set r' := max r 1 with hr'_def
  have hr' : 0 < r' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε := min (1 / 4) (min δ (δ / r')) with hε_def
  have hε0 : 0 < ε := by positivity
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hεδr : ε * r' ≤ δ := by
    have : ε ≤ δ / r' := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hr'] at this
  refine ⟨ε, hε0, lt_of_le_of_lt hε4 (by norm_num), max T1 (max T2 T3), ?_⟩
  intro P hP t ht hPt
  have hT1t : T1 ≤ t + 1 := by omega
  have hT2t : T2 ≤ t := by omega
  have hT3t : T3 ≤ t := by omega
  have hat := E.a_pos t
  have hat1 := E.a_pos (t + 1)
  obtain ⟨hP0, -, hPeq⟩ := hP t
  obtain ⟨hP10, hP1a, -⟩ := hP (t + 1)
  have hb1 := E.b_nonneg (t + 1)
  have hD1' := E.D_nonneg (t + 1)
  have hPa : P t < E.a t := by nlinarith
  have heq := hPeq hPa
  set y := (E.a t - P t) / E.a t with hy_def
  set z := (E.b (t + 1) + P (t + 1) + E.D (t + 1)) / E.a t with hz_def
  have hD1 : E.D (t + 1) ≤ E.a (t + 1) := by
    have := hT1 (t + 1) hT1t
    rw [div_lt_one hat1] at this
    exact this.le
  have hy : y ∈ Icc (1 / 2 : ℝ) 1 := by
    constructor
    · rw [hy_def, le_div_iff₀ hat]; nlinarith
    · rw [hy_def, div_le_one hat]; linarith
  have hGw0 : 0 ≤ E.G t * E.w (t + 1) := mul_nonneg (E.G_pos t).le (E.w_nonneg _)
  have hGw : E.G t * E.w (t + 1) ≤ Gb * wb :=
    mul_le_mul (hGb' t) (hwb' _) (E.w_nonneg _) hGb0.le
  have hz_eq : z = E.G t * E.w (t + 1) + (P (t + 1) + E.D (t + 1)) / E.a t := by
    rw [G_mul_w, hz_def]
    ring
  have hz : z ∈ Icc (0 : ℝ) (Gb * (wb + 2)) := by
    constructor
    · rw [hz_def]; positivity
    · have h1 : (P (t + 1) + E.D (t + 1)) / E.a (t + 1) ≤ 2 := by
        rw [div_le_iff₀ hat1]; linarith
      have h2 : z = E.G t * (E.w (t + 1) + (P (t + 1) + E.D (t + 1)) / E.a (t + 1)) := by
        rw [hz_def]
        unfold G w
        field_simp
        ring
      rw [h2]
      exact mul_le_mul (hGb' t) (by linarith [hwb' (t + 1)])
        (add_nonneg (E.w_nonneg _) (by positivity)) hGb0.le
  have hyz : (y, z) ∈ K := ⟨hy, hz⟩
  have h1K : ((1 : ℝ), E.G t * E.w (t + 1)) ∈ K :=
    ⟨⟨by norm_num, le_rfl⟩, hGw0, by nlinarith⟩
  have hfr : E.f t (y, z) ≤ r' := (hr t hT2t _ hyz).trans (le_max_left _ _)
  have hfn : 0 ≤ E.f t (y, z) := E.f_nonneg t _ (hKdom hyz)
  have hdy : |(y, z).1 - ((1 : ℝ), E.G t * E.w (t + 1)).1| ≤ δ := by
    show |y - 1| ≤ δ
    have : y - 1 = -(P t / E.a t) := by rw [hy_def]; field_simp; ring
    rw [this, abs_neg, abs_of_nonneg (div_nonneg hP0 hat.le), div_le_iff₀ hat]
    nlinarith
  have hdz : |(y, z).2 - ((1 : ℝ), E.G t * E.w (t + 1)).2| ≤ δ := by
    show |z - E.G t * E.w (t + 1)| ≤ δ
    rw [hz_eq, add_sub_cancel_left, ← heq, abs_of_nonneg (by positivity), div_le_iff₀ hat]
    calc E.f t (y, z) * P t ≤ r' * (ε * E.a t) := mul_le_mul hfr hPt.le hP0 hr'.le
      _ = (ε * r') * E.a t := by ring
      _ ≤ δ * E.a t := mul_le_mul_of_nonneg_right hεδr hat.le
  have hclose := hδT t hT3t _ hyz _ h1K hdy hdz
  have hle : E.f t (y, z) ≤ E.f t (1, E.G t * E.w (t + 1)) + η := by
    linarith [le_abs_self (E.f t (y, z) - E.f t (1, E.G t * E.w (t + 1)))]
  rw [← heq]
  exact mul_le_mul_of_nonneg_right hle hP0

/-- **Theorem 2 of the note (bubble necessity in OLG models).** Under Assumption 2 of the
note, if `R < G_d < G̲`, there are `ε > 0` and `T` such that every equilibrium satisfies
`P_t ≥ ε a_t` for all `t ≥ T`. In particular, all equilibria are asymptotically bubbly. -/
theorem bubble_necessity (hA : E.Assumption) (hR : E.autarkyRate < Gd E.D)
    (hG : Gd E.D < E.lowerGrowth) :
    ∃ ε > 0, ∃ T, ∀ P, E.IsPricePath P →
      (∀ t ≥ T, ε * E.a t ≤ P t) ∧ IsAsymptoticallyBubbly E.a E.D P := by
  -- `R ≥ 0`, since `f_t ≥ 0`
  have hR0 : (0 : EReal) ≤ E.autarkyRate := by
    apply le_limsup_of_frequently_le _ (by isBoundedDefault)
    exact Frequently.of_forall fun t => EReal.coe_nonneg.2
      (E.f_nonneg t _ ⟨show (0:ℝ) < 1 from one_pos, show (0:ℝ) ≤ _ from mul_nonneg (E.G_pos t).le (E.w_nonneg _)⟩)
  -- `R < u < R̄ < G_d`, and `η = R̄ - u`
  obtain ⟨u, hRu, huG⟩ := EReal.exists_between_coe_real hR
  obtain ⟨Rbar, huR, hRG⟩ := EReal.exists_between_coe_real huG
  have hu0 : 0 ≤ u := EReal.coe_nonneg.1 (hR0.trans hRu.le)
  have huR' : u < Rbar := EReal.coe_lt_coe_iff.1 huR
  have hRbar0 : 0 < Rbar := hu0.trans_lt huR'
  obtain ⟨ε, hε, -, T0, hlow⟩ := E.low_rate hA hG (η := Rbar - u) (by linarith)
  have hev1 : ∀ᶠ t in atTop, E.f t (1, E.G t * E.w (t + 1)) < u :=
    (eventually_lt_of_limsup_lt hRu (by isBoundedDefault)).mono fun t ht =>
      EReal.coe_lt_coe_iff.1 ht
  have hev2 : ∀ᶠ t in atTop, Rbar < E.G t :=
    (eventually_lt_of_lt_liminf (hRG.trans hG) (by isBoundedDefault)).mono fun t ht =>
      EReal.coe_lt_coe_iff.1 ht
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hev1.and hev2)
  -- near autarky, `R_t ≤ R̄` and the economy stays near autarky
  have step : ∀ P, E.IsPricePath P → ∀ t ≥ max T0 T1, P t < ε * E.a t →
      P (t + 1) + E.D (t + 1) ≤ Rbar * P t ∧ P (t + 1) < ε * E.a (t + 1) := by
    intro P hP t ht hPt
    have h1 := hlow P hP t (le_of_max_le_left ht) hPt
    obtain ⟨hf, hGt⟩ := hT1 t (le_of_max_le_right ht)
    have hP0 := (hP t).1
    have hc : P (t + 1) + E.D (t + 1) ≤ Rbar * P t :=
      h1.trans (mul_le_mul_of_nonneg_right (by linarith) hP0)
    refine ⟨hc, ?_⟩
    have hat := E.a_pos t
    have hGt' : Rbar * E.a t < E.a (t + 1) := by
      unfold G at hGt
      rwa [lt_div_iff₀ hat] at hGt
    have := E.D_nonneg (t + 1)
    have h2 := mul_lt_mul_of_pos_left hPt hRbar0
    have h3 := mul_lt_mul_of_pos_left hGt' hε
    nlinarith
  have hlower : ∀ P, E.IsPricePath P → ∀ t ≥ max T0 T1, ε * E.a t ≤ P t := by
    intro P hP t₀ ht₀
    by_contra hlt
    push Not at hlt
    have trapped : ∀ n, P (t₀ + n) < ε * E.a (t₀ + n) := by
      intro n
      induction n with
      | zero => simpa using hlt
      | succ n ih => exact (step P hP (t₀ + n) (by omega) ih).2
    have hbound : ∀ t ≥ t₀, P (t + 1) + E.D (t + 1) ≤ Rbar * P t := by
      intro t ht
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact (step P hP (t₀ + n) (by omega) (trapped n)).1
    have := autarky_trap hRbar0 (fun t => (hP t).1) E.D_nonneg hbound
    exact (not_lt.2 this) hRG
  refine ⟨ε, hε, max T0 T1, fun P hP => ⟨hlower P hP, ?_⟩⟩
  -- prices are positive: a zero price stays zero, contradicting the lower bound
  have hpos : ∀ t, 0 < P t := by
    intro t
    by_contra h0
    push Not at h0
    have hz : P t = 0 := le_antisymm h0 (hP t).1
    have hzero : ∀ n, P (t + n) = 0 := by
      intro n
      induction n with
      | zero => simpa using hz
      | succ n ih =>
        obtain ⟨-, -, heq⟩ := hP (t + n)
        have h1 := heq (by rw [ih]; exact E.a_pos _)
        rw [ih, mul_zero] at h1
        have := (hP (t + n + 1)).1
        have := E.D_nonneg (t + n + 1)
        rw [← add_assoc]
        linarith
    have h1 := hlower P hP (t + max T0 T1) (by omega)
    rw [hzero] at h1
    have := mul_pos hε (E.a_pos (t + max T0 T1))
    linarith
  refine ⟨isBubbly_of_summable E.D_nonneg hpos ?_, ε, hε,
    eventually_atTop.2 ⟨max T0 T1, hlower P hP⟩⟩
  -- `∑ D_t / P_t ≤ ε⁻¹ ∑ D_t / a_t < ∞`
  rw [← summable_nat_add_iff (max T0 T1)]
  refine (((summable_nat_add_iff (max T0 T1)).2 (E.summable_D_div_a hG)).div_const ε).of_nonneg_of_le
    (fun n => div_nonneg (E.D_nonneg _) (hpos _).le) fun n => ?_
  have ha := E.a_pos (n + max T0 T1)
  have hp := hpos (n + max T0 T1)
  have hl := hlower P hP (n + max T0 T1) (by omega)
  rw [div_div, div_le_div_iff₀ hp (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) (E.D_nonneg _)

/-- Assumptions 2 and 3 of HT: `G_t → G > 0`, `w_t → w ≥ 0`, each `f_t` is continuous, and
`f_t → f` uniformly on compact subsets of `ℝ₊₊ × ℝ₊`, with `f` continuous. -/
structure HTAssumption (G w : ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  G_pos : 0 < G
  w_nonneg : 0 ≤ w
  tendsto_G : Tendsto E.G atTop (𝓝 G)
  tendsto_w : Tendsto E.w atTop (𝓝 w)
  f_cont_t : ∀ t, ContinuousOn (E.f t) dom
  f_cont : ContinuousOn f dom
  f_unif : ∀ K ⊆ dom, IsCompact K → TendstoUniformlyOn E.f f atTop K

/-- Assumptions 2 and 3 of HT imply Assumption 2 of the note, with `R = f(1, Gw)` and
`G̲ = G`. -/
theorem HTAssumption.toAssumption {G w : ℝ} {f : ℝ × ℝ → ℝ} (h : E.HTAssumption G w f) :
    E.Assumption ∧ E.autarkyRate = (f (1, G * w) : EReal) ∧ E.lowerGrowth = (G : EReal) := by
  have hGbdd : BddAbove (range E.G) := h.tendsto_G.bddAbove_range
  have hwbdd : BddAbove (range E.w) := h.tendsto_w.bddAbove_range
  have hGlim : E.lowerGrowth = (G : EReal) := (EReal.tendsto_coe.2 h.tendsto_G).liminf_eq
  refine ⟨⟨hGbdd, hwbdd, ?_, h.f_cont_t, ?_, ?_⟩, ?_, hGlim⟩
  · -- `liminf G_t = G > 0`
    show (0 : EReal) < E.lowerGrowth
    rw [hGlim]
    exact_mod_cast h.G_pos
  · -- eventually `f_t ≤ max_K f + 1` on `K`
    intro K hK hKc
    obtain ⟨M, hM⟩ := hKc.bddAbove_image (h.f_cont.mono hK)
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 (h.f_unif K hK hKc) 1 one_pos)
    refine ⟨M + 1, T, fun t ht x hx => ?_⟩
    have h1 := hT t ht x hx
    have h2 : f x ≤ M := hM ⟨x, hx, rfl⟩
    rw [Real.dist_eq] at h1
    linarith [(abs_sub_lt_iff.1 h1).2]
  · -- `f` is uniformly continuous on `K`, and `f_t` is uniformly close to `f`
    intro K hK hKc η hη
    obtain ⟨δ, hδ, hδK⟩ := Metric.uniformContinuousOn_iff.1
      (hKc.uniformContinuousOn_of_continuous (h.f_cont.mono hK)) (η / 3) (by positivity)
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 (h.f_unif K hK hKc) (η / 3) (by positivity))
    refine ⟨δ / 2, by positivity, T, fun t ht x hx y hy h1 h2 => ?_⟩
    have hxy : dist x y < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact lt_of_le_of_lt (max_le h1 h2) (by linarith)
    have a1 := hδK x hx y hy hxy
    have a2 := hT t ht x hx
    have a3 := hT t ht y hy
    rw [Real.dist_eq] at a1 a2 a3
    obtain ⟨b1, b2⟩ := abs_sub_lt_iff.1 a1
    obtain ⟨b3, b4⟩ := abs_sub_lt_iff.1 a2
    obtain ⟨b5, b6⟩ := abs_sub_lt_iff.1 a3
    rw [abs_le]
    constructor <;> linarith
  · -- `f_t(1, G_t w_{t+1}) → f(1, G w)`
    obtain ⟨Gb, hGb⟩ := hGbdd
    obtain ⟨wb, hwb⟩ := hwbdd
    have hGb0 : 0 ≤ Gb := (E.G_pos 0).le.trans (hGb ⟨0, rfl⟩)
    set s : Set (ℝ × ℝ) := Icc 1 1 ×ˢ Icc 0 (Gb * wb) with hs_def
    have hs : s ⊆ dom := fun x hx => ⟨lt_of_lt_of_le one_pos hx.1.1, hx.2.1⟩
    have hsc : IsCompact s := isCompact_Icc.prod isCompact_Icc
    have hx : ((1 : ℝ), G * w) ∈ dom :=
      ⟨show (0 : ℝ) < 1 from one_pos, show (0 : ℝ) ≤ G * w from mul_nonneg h.G_pos.le h.w_nonneg⟩
    have hcont : ContinuousWithinAt f s ((1 : ℝ), G * w) := (h.f_cont _ hx).mono hs
    have hg : Tendsto (fun t => ((1 : ℝ), E.G t * E.w (t + 1))) atTop (𝓝[s] ((1 : ℝ), G * w)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
      · exact tendsto_const_nhds.prodMk_nhds
          (h.tendsto_G.mul (h.tendsto_w.comp (tendsto_add_atTop_nat 1)))
      · exact ⟨⟨le_rfl, le_rfl⟩, mul_nonneg (E.G_pos t).le (E.w_nonneg _),
          mul_le_mul (hGb ⟨t, rfl⟩) (hwb ⟨t + 1, rfl⟩) (E.w_nonneg _) hGb0⟩
    have hlim := (h.f_unif s hs hsc).tendsto_comp hcont hg
    exact (EReal.tendsto_coe.2 hlim).limsup_eq

/-- **Theorem 2 of HT.** Under Assumptions 1–3 of HT, if `f(1, Gw) < G_d < G`, then all
equilibria are asymptotically bubbly. -/
theorem HT_theorem_2 {G w : ℝ} {f : ℝ × ℝ → ℝ} (h : E.HTAssumption G w f)
    (h1 : (f (1, G * w) : EReal) < Gd E.D) (h2 : Gd E.D < G) :
    ∀ P, E.IsPricePath P → IsAsymptoticallyBubbly E.a E.D P := by
  obtain ⟨hA, hR, hG⟩ := h.toAssumption
  obtain ⟨ε, -, T, hP⟩ := E.bubble_necessity hA (hR ▸ h1) (hG ▸ h2)
  exact fun P hPP => (hP P hPP).2

end OLGEconomy

end BubbleNecessity
