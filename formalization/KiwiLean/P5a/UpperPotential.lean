module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Potential and concavity loss for dyadic clock densities

The estimates of (6) and (7) in `supporting/sharpwalk/upper.md`. The logarithm is
written as a difference to make the cancellation in the loss explicit. -/

@[expose] public section

namespace KiwiLean.P5a
open Real

noncomputable def clockPotential (ρ x : ℝ) : ℝ := x + ρ * (log (ρ + x) - log ρ)
noncomputable def clockWeight (ρ x : ℝ) : ℝ := 1 + ρ / (ρ + x)
noncomputable def clockLoss (ρ x y : ℝ) : ℝ :=
  clockPotential ρ y + clockWeight ρ y * (x - y) - clockPotential ρ x

variable {ρ x y : ℝ}

theorem clockPotential_bounds (hρ : 0 < ρ) (hx : 0 ≤ x) :
    x ≤ clockPotential ρ x ∧ clockPotential ρ x ≤ 2 * x := by
  have h₁ := Real.log_le_log hρ (le_add_of_nonneg_right hx)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < (ρ + x) / ρ by positivity)
  rw [Real.log_div (by positivity) hρ.ne'] at h₂
  unfold clockPotential
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hρ.le (sub_nonneg.mpr h₁))
  · have h₃ := mul_le_mul_of_nonneg_left h₂ hρ.le
    have : ρ * ((ρ + x) / ρ) = ρ + x := by field_simp
    linarith only [h₃, this]

theorem clockWeight_bounds (hρ : 0 < ρ) (hx : 0 ≤ x) :
    1 ≤ clockWeight ρ x ∧ clockWeight ρ x ≤ 2 := by
  unfold clockWeight
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have h : ρ / (ρ + x) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith

theorem clockLoss_le (hρ : 0 < ρ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    clockLoss ρ x y ≤ x + y := by
  obtain ⟨h₁,h₂⟩ := clockWeight_bounds hρ hy
  unfold clockLoss
  linarith only [(clockPotential_bounds hρ hy).2, (clockPotential_bounds hρ hx).1,
    mul_le_mul_of_nonneg_right h₂ hx, mul_le_mul_of_nonneg_right h₁ hy]

/-- A one-sided quadratic remainder for the logarithm. -/
theorem log_remainder {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (haM : a ≤ M) (hbM : b ≤ M) :
    (a - b) ^ 2 / (2 * M * b) ≤ (a - b) / b - (log a - log b) := by
  have hM : 0 < M := ha.trans_le haM
  let f (t : ℝ) := (t - b) / b - log t - (t - b) ^ 2 / (2 * M * b)
  let g (t : ℝ) := (t - b) * (M - t) / (b * t * M)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have ht' := (hasDerivAt_id' t).sub_const b
    have h := ((ht'.div_const b).sub (Real.hasDerivAt_log ht.ne')).sub
      ((ht'.pow 2).div_const (2 * M * b))
    convert h using 1
    unfold g
    norm_num
    field_simp
  have h : f b ≤ f a := by
    rcases lt_trichotomy a b with h | h | h
    · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g h
        (fun t ht => (hd t (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => hd t (ha.trans ht.1))
      have ht₀ := ha.trans ht.1
      have hsign : g t ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.le)
          (sub_nonneg.mpr (ht.2.le.trans hbM))) (by positivity)
      rw [he, div_le_iff₀ (sub_pos.mpr h), zero_mul] at hsign
      exact sub_nonpos.mp hsign
    · rw [h]
    · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g h
        (fun t ht => (hd t (hb.trans_le ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => hd t (hb.trans ht.1))
      have ht₀ := hb.trans ht.1
      have hsign : 0 ≤ g t := div_nonneg
        (mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr (ht.2.le.trans haM)))
        (by positivity)
      rw [he, le_div_iff₀ (sub_pos.mpr h), zero_mul] at hsign
      exact sub_nonneg.mp hsign
  simp [f] at h
  linarith only [h]

theorem clockLoss_lower {M : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxM : ρ + x ≤ M) (hyM : ρ + y ≤ M) :
    ρ * (x - y) ^ 2 / (2 * M * (ρ + y)) ≤ clockLoss ρ x y := by
  have h := log_remainder (by positivity) (by positivity) hxM hyM
  rw [add_sub_add_left_eq_sub] at h
  unfold clockLoss clockPotential clockWeight
  simpa only [mul_div_assoc'] using (show ρ * ((x - y) ^ 2 / (2 * M * (ρ + y))) ≤
    y + ρ * (log (ρ + y) - log ρ) + (1 + ρ / (ρ + y)) * (x - y) -
    (x + ρ * (log (ρ + x) - log ρ)) by
      convert mul_le_mul_of_nonneg_left h hρ.le using 1
      ring)

theorem clockLoss_nonneg (hρ : 0 < ρ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ clockLoss ρ x y := by
  apply le_trans _ (clockLoss_lower hρ hx hy (le_max_left _ _) (le_max_right _ _))
  positivity

/-- First inequality of (6). -/
theorem clockLoss_curvature (hρ : 0 < ρ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y) ^ 2 / (2 * ρ * (1 + max x y / ρ) ^ 2) ≤ clockLoss ρ x y := by
  have h₁ := add_le_add_right (le_max_left x y) ρ
  have h₂ := add_le_add_right (le_max_right x y) ρ
  apply le_trans _ (clockLoss_lower hρ hx hy h₁ h₂)
  calc
    _ = ρ * (x - y) ^ 2 / (2 * (ρ + max x y) * (ρ + max x y)) := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left h₂ (by positivity))

/-- Second inequality of (6), with explicit constant two. -/
theorem clockWeight_variance (hρ : 0 < ρ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * (clockWeight ρ x - clockWeight ρ y) ^ 2 ≤ 2 * clockLoss ρ x y := by
  let M := (ρ + x) * (ρ + y) / ρ
  have h₁ : ρ + x ≤ M := (le_div_iff₀ hρ).mpr
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) (by positivity))
  have h₂ : ρ + y ≤ M := (le_div_iff₀ hρ).mpr (by nlinarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left (clockLoss_lower hρ hx hy h₁ h₂)
    (show (0 : ℝ) ≤ 2 by norm_num))
  calc
    _ ≤ (ρ + x) * (clockWeight ρ x - clockWeight ρ y) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hρ.le) (sq_nonneg _)
    _ = _ := by
      unfold clockWeight M
      field_simp
      ring

open Finset
open scoped BigOperators

/-- Cubing the normalized 2/3 moment converts (6) into the weighted
third-moment estimate used for Hölder's inequality. -/
private theorem weighted_cube (hρ : 0 < ρ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let w := 1 + max x y / ρ
    let z := |x - y| / ρ ^ (2 / 3 : ℝ)
    w * (z ^ (2 / 3 : ℝ) / w) ^ (3 : ℝ) ≤
      2 * clockLoss ρ x y / ρ ^ (1 / 3 : ℝ) := by
  intro w z
  have hw : 0 < w := by unfold w; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have hscale : (ρ ^ (2 / 3 : ℝ)) ^ 2 = ρ * ρ ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast hρ.le, show (2 / 3 : ℝ) * ↑(2 : ℕ) = 1 + 1 / 3 by norm_num,
      Real.rpow_add hρ, Real.rpow_one]
  rw [Real.div_rpow (by positivity) hw.le, ← Real.rpow_mul hz,
    show (2 / 3 : ℝ) * 3 = 2 by norm_num, Real.rpow_two,
    show w ^ (3 : ℝ) = w ^ (3 : ℕ) by norm_cast]
  unfold z
  rw [div_pow, sq_abs, hscale]
  have h : (x - y) ^ 2 / (2 * ρ * w ^ 2) ≤ clockLoss ρ x y :=
    clockLoss_curvature hρ hx hy
  field_simp at h ⊢
  linarith only [h]

/-- Equation (7) for any finite family of child densities and the
corresponding parent densities, with means at most ρ. -/
theorem mean_clock_imbalance {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (hρ : 0 < ρ) {X Y : ι → ℝ} (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i)
    (hx : (𝔼 i ∈ s, X i) ≤ ρ) (hy : (𝔼 i ∈ s, Y i) ≤ ρ) :
    (𝔼 i ∈ s, (|X i - Y i| / ρ ^ (2 / 3 : ℝ)) ^ (2 / 3 : ℝ)) ≤
      (3 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) *
      ((𝔼 i ∈ s, clockLoss ρ (X i) (Y i)) / ρ ^ (1 / 3 : ℝ)) ^ (1 / 3 : ℝ) := by
  let w (i : ι) := 1 + max (X i) (Y i) / ρ
  let f (i : ι) := (|X i - Y i| / ρ ^ (2 / 3 : ℝ)) ^ (2 / 3 : ℝ) / w i
  have hw (i : ι) : 0 < w i := by
    have := hX i
    unfold w
    positivity
  have hf (i : ι) : 0 ≤ f i := div_nonneg (by positivity) (hw i).le
  have h₁ : (𝔼 i ∈ s, w i) ≤ 3 := by
    have hm : (𝔼 i ∈ s, max (X i) (Y i)) ≤ 2 * ρ := by
      apply le_trans (expect_le_expect (g := fun i => X i + Y i)
        (fun i _ => max_le (le_add_of_nonneg_right (hY i)) (le_add_of_nonneg_left (hX i))))
      rw [expect_add_distrib]
      linarith only [hx, hy]
    unfold w
    rw [expect_add_distrib, expect_const hs, ← expect_div]
    linarith only [(div_le_iff₀ hρ).mpr hm]
  have h₂ : (𝔼 i ∈ s, w i * f i ^ (3 : ℝ)) ≤
      2 * ((𝔼 i ∈ s, clockLoss ρ (X i) (Y i)) / ρ ^ (1 / 3 : ℝ)) := by
    rw [← mul_div_assoc, mul_expect, expect_div]
    exact expect_le_expect fun i _ => weighted_cube hρ (hX i) (hY i)
  have hh := Real.compact_inner_le_weight_mul_Lp_of_nonneg s (show (1 : ℝ) ≤ 3 by norm_num)
    (fun i => (hw i).le) hf
  have hwf (i : ι) : w i * f i = (|X i - Y i| / ρ ^ (2 / 3 : ℝ)) ^ (2 / 3 : ℝ) := by
    unfold f
    exact mul_div_cancel₀ _ (hw i).ne'
  simp_rw [hwf, show (1 : ℝ) - 3⁻¹ = 2 / 3 by norm_num, show (3 : ℝ)⁻¹ = 1 / 3 by norm_num] at hh
  have h₃ : 0 ≤ (𝔼 i ∈ s, w i * f i ^ (3 : ℝ)) := expect_nonneg fun i _ =>
    mul_nonneg (hw i).le (Real.rpow_nonneg (hf i) _)
  have h₄ : 0 ≤ (𝔼 i ∈ s, clockLoss ρ (X i) (Y i)) :=
    expect_nonneg fun i _ => clockLoss_nonneg hρ (hX i) (hY i)
  apply hh.trans
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul (Real.rpow_le_rpow (expect_nonneg fun i _ => (hw i).le) h₁ (by norm_num))
    (Real.rpow_le_rpow h₃ h₂ (by norm_num)) (Real.rpow_nonneg h₃ _) (by positivity)

end KiwiLean.P5a
