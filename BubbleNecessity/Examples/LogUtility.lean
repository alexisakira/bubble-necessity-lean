import BubbleNecessity.Common.GrowthRate

/-!
# The young with Cobb–Douglas utility (§3 of HT)

The young have utility `(1 - β) log y + β log z`, income `w`, and buy `x` shares at price `P`,
each paying `R = P' + D'` next period: `y = w - P x` and `z = R x`. We show that buying the whole
asset (`x = 1`) is optimal if and only if `P = β w`: the young save a fraction `β` of income.

Also `isBubbly_iff_summable`: with positive prices, the asset has a bubble iff
`∑ D_t / P_t < ∞` (Lemma 1 of HT in the form used in §3).
-/

open Real Set Filter

namespace BubbleNecessity

/-- `x` maximizes `(1 - β) log(w - P x) + β log(R x)` over plans with positive consumption. -/
def IsLogOptimal (β w P R x : ℝ) : Prop :=
  0 < w - P * x ∧ 0 < R * x ∧ ∀ x', 0 < w - P * x' → 0 < R * x' →
    (1 - β) * log (w - P * x') + β * log (R * x') ≤ (1 - β) * log (w - P * x) + β * log (R * x)

variable {β w P R : ℝ}

/-- With `P, R > 0`, the demand `x* = β w / P` is the unique optimum. -/
lemma log_util_lt (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hP : 0 < P) (hR : 0 < R) {x : ℝ}
    (hy : 0 < w - P * x) (hz : 0 < R * x) (hx : x ≠ β * w / P) :
    (1 - β) * log (w - P * x) + β * log (R * x) <
      (1 - β) * log (w - P * (β * w / P)) + β * log (R * (β * w / P)) := by
  set xs := β * w / P with hxs
  have hxs0 : 0 < xs := by positivity
  have hys : w - P * xs = (1 - β) * w := by rw [hxs]; field_simp
  have hys0 : 0 < w - P * xs := by rw [hys]; nlinarith
  have hx0 : 0 < x := pos_of_mul_pos_right hz hR.le
  have h1 : log (w - P * x) - log (w - P * xs) ≤ (w - P * x) / (w - P * xs) - 1 := by
    rw [← log_div hy.ne' hys0.ne']
    exact log_le_sub_one_of_pos (div_pos hy hys0)
  have h2 : log (R * x) - log (R * xs) < x / xs - 1 := by
    rw [← log_div hz.ne' (mul_pos hR hxs0).ne', mul_div_mul_left _ _ hR.ne']
    refine log_lt_sub_one_of_pos (div_pos hx0 hxs0) ?_
    intro h
    exact hx ((div_eq_one_iff_eq hxs0.ne').1 h)
  have hid : (1 - β) * ((w - P * x) / (w - P * xs) - 1) + β * (x / xs - 1) = 0 := by
    rw [hys, hxs]
    field_simp
    ring
  have h1' := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - β)
  have h2' := mul_lt_mul_of_pos_left h2 hβ0
  linarith

/-- **The young save a fraction `β` of income**: with `R > 0`, `x = 1` is optimal iff
`P = β w`. -/
theorem isLogOptimal_one_iff (hβ0 : 0 < β) (hβ1 : β < 1) (hw : 0 < w) (hR : 0 < R) :
    IsLogOptimal β w P R 1 ↔ P = β * w := by
  constructor
  · rintro ⟨hy, -, hopt⟩
    -- `P > 0`, else buying two shares is strictly better
    have hP : 0 < P := by
      by_contra hP
      push Not at hP
      have h2 := hopt 2 (by linarith) (by linarith)
      have hl1 : log (w - P * 1) ≤ log (w - P * 2) := log_le_log hy (by linarith)
      have hl2 : log (R * 1) < log (R * 2) := log_lt_log (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_left hl1 (by linarith : (0 : ℝ) ≤ 1 - β)
      have := mul_lt_mul_of_pos_left hl2 hβ0
      linarith
    by_contra hne
    have hx : (1 : ℝ) ≠ β * w / P := fun h => hne (by field_simp at h; linarith)
    have hlt := log_util_lt hβ0 hβ1 hw hP hR hy (by linarith) hx
    have hys : 0 < w - P * (β * w / P) := by
      rw [show w - P * (β * w / P) = (1 - β) * w by field_simp]; nlinarith
    have hle := hopt (β * w / P) hys (by positivity)
    linarith
  · intro hP
    have hP0 : 0 < P := by rw [hP]; positivity
    have h1 : β * w / P = 1 := by rw [hP]; field_simp
    refine ⟨by rw [hP]; nlinarith, by linarith, fun x' hy hz => ?_⟩
    by_cases hx : x' = β * w / P
    · rw [hx, h1]
    · have := log_util_lt hβ0 hβ1 hw hP0 hR hy hz hx
      rw [h1] at this
      exact this.le

/-- With positive prices, the asset has a bubble iff `∑ D_t / P_t < ∞` (Lemma 1 of HT). -/
theorem isBubbly_iff_summable {D P : ℕ → ℝ} (hD : ∀ t, 0 ≤ D t) (hP : ∀ t, 0 < P t) :
    IsBubbly D P ↔ Summable fun t => D t / P t :=
  ⟨fun h => (fundValue_lt_iff_summable (grossReturn_pos hD hP) hD
    (noArbitrage_grossReturn hD hP) hP 0).1 h.2, isBubbly_of_summable hD hP⟩

end BubbleNecessity
