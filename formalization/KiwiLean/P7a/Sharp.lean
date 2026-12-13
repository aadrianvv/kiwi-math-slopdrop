import KiwiLean.P7a.Basic

/-! The final numerical comparison of the row lower bound with the edge budget. -/
namespace KiwiLean.P7a
open Filter

/-- The square-root coefficient vanishes unless the limiting ratio is reciprocal. -/
noncomputable def correction (c q : ℝ) (k : ℕ) : ℝ :=
  if (k : ℝ) * q = 1 then Real.sqrt (c - (k : ℝ) * (k + 1) * (1 / 2 - q)) / k else 0

/-- If the row gap is negative, the imbalance alone pays for the lower bound.
Otherwise the two linear factors cancel the square of the imbalance. -/
private lemma sharp_product {x g Δ M u v : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g)
    (hd : 0 ≤ Δ) (hm : 0 ≤ M) (hu : x + Δ ≤ u) (hv : x + g - Δ ≤ v)
    (hrow : 0 ≤ v → u * v ≤ M) :
    x ^ 2 + x * g ≤ M + Δ ^ 2 := by
  rcases le_total (x + g) Δ with h | h
  · have hs := mul_le_mul (le_add_of_nonneg_right hg : x ≤ x + g) le_rfl
      (add_nonneg hx hg) (add_nonneg hx hg)
    have hsq := (sq_le_sq₀ (add_nonneg hx hg) hd).mpr h
    linarith only [hs, hsq, hm]
  · have hv' := sub_nonneg.mpr h
    have hu' := add_nonneg hx hd
    have hp := mul_le_mul hu hv hv' (hu'.trans hu)
    linarith only [hp, hrow (hv'.trans hv), mul_nonneg hd hg]

/-- At saturation, the row count and edge budget rule out a further constant
improvement over the prescribed square-root term. -/
theorem sharp {c q : ℝ} {k : ℕ} (hc : 0 < c) (hq : 0 < q)
    (ht : q ≤ 1 / 3) (hk : 3 ≤ k) (hkq : (k : ℝ) * q ≤ 1)
    (C : ℝ) (hC : 1 ≤ C) :
    ∃ H : ℝ, C ≤ H ∧ ∀ᶠ n : ℕ in atTop, ∀ (r Δ M b : ℝ),
      0 ≤ Δ → 0 ≤ M → 0 ≤ r → r * q = k + 1 →
      b = q * n / 2 - (correction c q k * Real.sqrt n + H) →
      M + Δ ^ 2 ≤ (c - r * (1 / 2 - q)) * n →
      (C ≤ (n : ℝ) / 2 - k * b - Δ →
       ((n : ℝ) / 2 + Δ - r * b / (k + 1) - C) * ((n : ℝ) / 2 - Δ - k * b - C) ≤ M) → False := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hj : 0 < (k : ℝ) + 1 := by linarith
  -- The quotient is zero when k * q = 1.
  let H := C + 1 + 2 * c / (1 - k * q)
  have hdiv : 0 ≤ 2 * c / (1 - k * q) :=
    div_nonneg (by positivity) (sub_nonneg.mpr hkq)
  have hh : C + 1 ≤ H := le_add_of_nonneg_right hdiv
  refine ⟨H, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro r Δ M b hd hm hr hrq hb budget rows
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  let h := correction c q k * Real.sqrt n + H
  have hcorr : 0 ≤ correction c q k := by unfold correction; split <;> positivity
  have hh' : H ≤ h := le_add_of_nonneg_left (mul_nonneg hcorr (Real.sqrt_nonneg _))
  have hpos : 0 < h := by linarith
  have hx : 0 < k * h - C := by
    linarith only [mul_le_mul_of_nonneg_right hk' hpos.le, hC, hh, hh']
  have hg : 0 ≤ (1 - k * q) * n / 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hkq) hn'.le) (by norm_num)
  have hratio : (k : ℝ) ≤ r / (k + 1) := by
    apply (le_div_iff₀ hj).mpr
    apply le_of_mul_le_mul_right _ hq
    linarith only [mul_le_mul_of_nonneg_right hkq hj.le, hrq]
  change b = q * n / 2 - h at hb
  have hb' : (n : ℝ) / 2 - r * b / (k + 1) = r / (k + 1) * h := by
    rw [hb]
    field_simp
    linarith only [congrArg (fun t : ℝ => t * n) hrq]
  have hu : k * h - C + Δ ≤ (n : ℝ) / 2 + Δ - r * b / (k + 1) - C := by
    linarith only [hb', mul_le_mul_of_nonneg_right hratio hpos.le]
  have hv : k * h - C + (1 - k * q) * n / 2 - Δ ≤ (n : ℝ) / 2 - Δ - k * b - C := by
    rw [hb]
    linarith
  have lower := sharp_product hx.le hg hd hm hu hv (fun hv' => rows (by linarith only [hv']))
  rcases hkq.eq_or_lt with he | hl
  · have hr' : r = (k : ℝ) * (k + 1) := by
      apply mul_right_cancel₀ hq.ne'
      linarith only [hrq, congrArg (fun t : ℝ => t * (k + 1)) he]
    let a := c - (k : ℝ) * (k + 1) * (1 / 2 - q)
    rw [hr'] at budget
    change M + Δ ^ 2 ≤ a * n at budget
    have ha : 0 ≤ a := nonneg_of_mul_nonneg_left
      ((add_nonneg hm (sq_nonneg _)).trans budget) hn'
    have hroot : Real.sqrt a * Real.sqrt n < k * h - C := by
      have heq : k * h = Real.sqrt a * Real.sqrt n + k * H := by
        unfold h correction
        rw [ite_eq_left he, mul_add, ← mul_assoc, mul_div_cancel₀ _ hk₀.ne']
      linarith only [heq, mul_le_mul_of_nonneg_right hk' (show 0 ≤ H by linarith), hC, hh]
    have hs := (sq_lt_sq₀ (by positivity) hx.le).mpr hroot
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hn'.le] at hs
    linarith only [lower, budget, hs, mul_nonneg hx.le hg]
  · have he : 2 * c < (k * h - C) * (1 - k * q) := by
      apply (div_lt_iff₀ (sub_pos.mpr hl)).mp
      have hh'' : 2 * c / (1 - k * q) < H - C := by unfold H; linarith
      linarith only [hh'', hh', mul_le_mul_of_nonneg_right hk' hpos.le, hpos]
    have hcost : 0 ≤ r * (1 / 2 - q) := mul_nonneg hr (by linarith only [ht])
    linarith only [lower, budget, mul_lt_mul_of_pos_right he hn',
      mul_nonneg hcost hn'.le, sq_nonneg (k * h - C)]

end KiwiLean.P7a
