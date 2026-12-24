import KiwiLean.R411.HalfLineKernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Rational brackets for the trigonometric grid

Alternating sine sums give certified brackets at any even truncation
order. The lower endpoint for π is used in both sums, with the change in
sine bounded by the angular uncertainty.
-/

namespace KiwiLean.R411

open Real Filter Finset
open scoped Topology

def piLower : ℚ := 3.14159265358979323846
def piUpper : ℚ := 3.14159265358979323847

theorem piLower_lt : (piLower : ℝ) < π := by
  convert Real.pi_gt_d20 using 1
  norm_num [piLower]

theorem piUpper_gt : π < (piUpper : ℝ) := by
  convert Real.pi_lt_d20 using 1
  norm_num [piUpper]

def sineSeries (x : ℚ) (m : ℕ) :=
  ∑ j ∈ range m, (-1 : ℚ)^j * (x^(2*j+1) / (2*j+1).factorial)

private theorem diminishing_sine_terms {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 2) :
    Antitone (fun j : ℕ => x^(2*j+1) / (2*j+1).factorial) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [show 2*(j+1)+1 = (2*j+1)+1+1 by omega, Nat.factorial_succ,
    Nat.factorial_succ (2*j+1), pow_succ, pow_succ, Nat.cast_mul, Nat.cast_mul]
  have h : x^2 ≤ (((2*j+1+1+1 : ℕ) : ℝ) * ((2*j+1+1 : ℕ) : ℝ)) := by
    push_cast
    nlinarith [sq_nonneg (j : ℝ)]
  field_simp
  rw [mul_assoc (x^(2*j+1))]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hx _)

theorem sineSeries_bounds {x : ℚ} (hx : 0 ≤ (x : ℝ)) (hb : (x : ℝ) ≤ 2) (m : ℕ) :
    (sineSeries x (2*m) : ℝ) ≤ Real.sin x ∧ Real.sin x ≤ (sineSeries x (2*m+1) : ℝ) := by
  let f := fun j : ℕ => (x : ℝ)^(2*j+1) / (2*j+1).factorial
  have ht : Tendsto (fun n => ∑ j ∈ range n, (-1 : ℝ)^j * f j)
      atTop (𝓝 (Real.sin x)) := by
    simpa only [f, ← mul_div_assoc] using (Real.hasSum_sin x).tendsto_sum_nat
  have ha := diminishing_sine_terms hx hb
  simpa only [sineSeries, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_one, Rat.cast_div, Rat.cast_natCast, f] using
    And.intro (ha.alternating_series_le_tendsto ht m) (ha.tendsto_le_alternating_series ht m)

def gridLower (n j : ℕ) := (j : ℚ) * (piLower / (2*n))
def gridUpper (n j : ℕ) := (j : ℚ) * (piUpper / (2*n))

def sineLower (m n j : ℕ) := max 0 (sineSeries (gridLower n j) (2*m))
def sineUpper (m n j : ℕ) :=
  sineSeries (gridLower n j) (2*m+1) + (gridUpper n j - gridLower n j)

theorem grid_sine_bounds {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) (m : ℕ) :
    (sineLower m n j : ℝ) ≤ Real.sin (ang n j) ∧
    Real.sin (ang n j) ≤ (sineUpper m n j : ℝ) := by
  have h0 : 0 ≤ (gridLower n j : ℝ) := by unfold gridLower piLower; positivity
  have hl : (gridLower n j : ℝ) ≤ ang n j := by
    unfold gridLower ang
    push_cast
    gcongr
    exact piLower_lt.le
  have hu : ang n j ≤ (gridUpper n j : ℝ) := by
    unfold gridUpper ang
    push_cast
    gcongr
    exact piUpper_gt.le
  have hp : ang n j ≤ π/2 := by
    rw [← ang_self hn]
    unfold ang
    gcongr
  have ht := sineSeries_bounds h0 (by linarith [Real.pi_lt_four]) m
  unfold sineLower sineUpper
  rw [Rat.cast_max, Rat.cast_zero, Rat.cast_add, Rat.cast_sub]
  constructor
  · exact max_le (Real.sin_nonneg_of_nonneg_of_le_pi (h0.trans hl) (by linarith [Real.pi_pos]))
      (ht.1.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hp hl))
  · have hh := Real.abs_sin_sub_sin_le (ang n j) (gridLower n j)
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hh
    linarith only [ht.2, (le_abs_self _).trans hh, hu]

#print axioms grid_sine_bounds

end KiwiLean.R411
