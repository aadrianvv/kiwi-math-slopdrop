module

public import KiwiLean.Audit1_1Core
public import KiwiLean.Audit1_1Fractions
public import KiwiLean.Audit1_1MomentDefs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Coefficient bounds from the explicit triangular Poisson–Bessel moments. -/

@[expose] public section
namespace KiwiLean.Audit1_1

open Finset PowerSeries

private theorem cast_neg_pow_re (h : ℕ) : ((-1:ℂ)^h).re = (-1:ℝ)^h := by
  have hcast : (((-1:ℝ)^h : ℝ):ℂ) = (-1:ℂ)^h := by simp [Complex.ofReal_pow]
  rw [← hcast, Complex.ofReal_re]

private def remainderTotal (w : ℕ → ℚ) (n : ℕ) : ℝ :=
  ∑ a ∈ triangularPairs n, ((w (n-triangular a.1-triangular a.2) : ℚ) : ℝ)

private theorem remainderTotal_le (w : ℕ → ℚ) (n : ℕ) {B : ℚ} (h : ∀ k, |w k| ≤ B) :
    remainderTotal w n ≤ ((triangularPairs n).card : ℝ)*(B:ℝ) := by
  unfold remainderTotal
  calc
    _ ≤ ∑ a ∈ triangularPairs n, (B:ℝ) := by
      apply sum_le_sum
      intro a _
      exact_mod_cast (le_abs_self _).trans (h (n-triangular a.1-triangular a.2))
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem residualMoment_zero_le_card (ζ : ℂ) (n : ℕ) (hζ : ‖ζ‖ = 1) :
    residualMoment ζ 0 n ≤ ((triangularPairs n).card : ℝ) := by
  calc
    _ ≤ ∑ a ∈ triangularPairs n, (1:ℝ) := by
      unfold residualMoment
      apply sum_le_sum
      intro a _
      simp only [pow_zero, mul_one]
      apply (Complex.re_le_norm _).trans_eq
      rw [norm_pow, hζ, one_pow]
    _ = _ := by simp

/-- The degree-zero residual function contributes at most one per triangular pair. -/
theorem f0_upper {n : ℕ} (hn : 1 ≤ n) :
    ((coeff n (normalizedF 0) : ℚ) : ℝ) ≤ 6*n := by
  rw [normalizedF, rSeries, triSeries_sq_mul_coeff]
  change (Rat.castHom ℝ) _ ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ a ∈ triangularPairs n, (1:ℝ) := by
      apply sum_le_sum
      intro a _
      rw [coeff_geom (by decide : (0:ℕ) < 2)]
      split <;> simp
    _ = ((triangularPairs n).card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_triangularPairs_le hn

private theorem f1_expansion (n : ℕ) :
    ((coeff n (normalizedF 1) : ℚ) : ℝ) =
      (1/8)*residualMoment (-1) 2 n + (3/4)*residualMoment (-1) 1 n +
      (15/16)*residualMoment (-1) 0 n + remainderTotal remainder1 n := by
  rw [normalizedF, rSeries_one_eq_R1, triSeries_sq_mul_coeff]
  change (Rat.castHom ℝ) _ = _
  rw [map_sum]
  simp only [residualMoment, remainderTotal, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  let h := n-triangular a.1-triangular a.2
  change ((coeff h R1 : ℚ) : ℝ) =
    (1/8)*(((-1:ℂ)^h).re*(h:ℝ)^2) +
    (3/4)*(((-1:ℂ)^h).re*(h:ℝ)^1) + (15/16)*(((-1:ℂ)^h).re*(h:ℝ)^0) +
    (remainder1 h : ℝ)
  rw [coeff_R1, cast_neg_pow_re, p1]
  push_cast
  ring

private theorem f2_expansion (n : ℕ) :
    ((coeff n (normalizedF 2) : ℚ) : ℝ) =
      (1/576)*residualMoment (-1) 4 n + (5/144)*residualMoment (-1) 3 n +
      (71/288)*residualMoment (-1) 2 n + (35/48)*residualMoment (-1) 1 n +
      (2551/3456)*residualMoment (-1) 0 n + (1/16)*residualMoment Complex.I 1 n +
      (1/8)*residualMoment Complex.I 0 n + remainderTotal remainder2 n := by
  rw [normalizedF, rSeries_two_eq_R2, triSeries_sq_mul_coeff]
  change (Rat.castHom ℝ) _ = _
  rw [map_sum]
  simp only [residualMoment, remainderTotal, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  let h := n-triangular a.1-triangular a.2
  change ((coeff h R2 : ℚ) : ℝ) =
    (1/576)*(((-1:ℂ)^h).re*(h:ℝ)^4) + (5/144)*(((-1:ℂ)^h).re*(h:ℝ)^3) +
    (71/288)*(((-1:ℂ)^h).re*(h:ℝ)^2) + (35/48)*(((-1:ℂ)^h).re*(h:ℝ)^1) +
    (2551/3456)*(((-1:ℂ)^h).re*(h:ℝ)^0) + (1/16)*((Complex.I^h).re*(h:ℝ)^1) +
    (1/8)*((Complex.I^h).re*(h:ℝ)^0) + (remainder2 h : ℝ)
  rw [coeff_R2, cast_neg_pow_re, p2, ← phaseI_eq_complex_re]
  push_cast
  ring

private theorem residualMoment_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) {j n : ℕ} {B : ℝ}
    (h : ‖triangularMoment ζ j n‖ ≤ B) : residualMoment ζ j n ≤ B :=
  (le_abs_self _).trans ((abs_residualMoment_le ζ j n hζ).trans h)

/-- The exact coefficient bound for the index-one contribution. -/
theorem f1_upper (H : PoissonMomentBounds) {n : ℕ} (hn : 9500 ≤ n) :
    ((coeff n (normalizedF 1) : ℚ) : ℝ) ≤
      (1/5)*momentScale n 5 + (9/4)*momentScale n 3 + (15/2)*n := by
  rw [f1_expansion]
  have h1 := residualMoment_le (by simp) (H.neg_one n hn)
  have h2 := residualMoment_le (by simp) (H.neg_two n hn)
  have h0 := residualMoment_zero_le_card (-1) n (by simp)
  have hr := remainderTotal_le remainder1 n abs_remainder1_le
  have hc : ((triangularPairs n).card:ℝ) ≤ 6*n := by
    exact_mod_cast (card_triangularPairs_le (by omega : 1 ≤ n))
  norm_num at hr
  linarith only [h0, h1, h2, hr, hc]

/-- The exact coefficient bound at an odd, favorable phase for the
index-two contribution. -/
theorem f2_upper (H : PoissonMomentBounds) {n : ℕ} (hn : 9500 ≤ n) (hodd : Odd n)
    (hcos : (99/100 : ℝ) ≤ Real.cos (Real.pi * Real.sqrt ((n:ℝ)+1/4)-11*Real.pi/4)) :
    ((coeff n (normalizedF 2) : ℚ) : ℝ) ≤
      -(43/10000)*momentScale n 9 + (2/25)*momentScale n 7 + (2/5)*momentScale n 5 +
      (41/10)*momentScale n 3 + 8*n := by
  rw [f2_expansion]
  have h1 := residualMoment_le (by simp) (H.neg_one n hn)
  have h2 := residualMoment_le (by simp) (H.neg_two n hn)
  have h3 := residualMoment_le (by simp) (H.neg_three n hn)
  have h4 : (1/576)*residualMoment (-1) 4 n ≤ -(43/10000)*momentScale n 9 := by
    rw [residualMoment_neg_one, hodd.neg_one_pow, neg_one_mul]
    linarith only [H.neg_four n hn hcos]
  have hi := residualMoment_le (by simp) (H.imag_one n hn)
  have h0 := residualMoment_zero_le_card (-1) n (by simp)
  have hI0 := residualMoment_zero_le_card Complex.I n (by simp)
  have hr := remainderTotal_le remainder2 n abs_remainder2_le
  have hc : ((triangularPairs n).card:ℝ) ≤ 6*n := by
    exact_mod_cast (card_triangularPairs_le (by omega : 1 ≤ n))
  have hc0 : 0 ≤ ((triangularPairs n).card:ℝ) := by positivity
  norm_num at hr
  linarith only [h0, hI0, h1, h2, h3, h4, hi, hr, hc, hc0, momentScale_nonneg n 3,
    momentScale_nonneg n 5, momentScale_nonneg n 7]

end KiwiLean.Audit1_1

#print axioms KiwiLean.Audit1_1.f0_upper
#print axioms KiwiLean.Audit1_1.f1_upper
#print axioms KiwiLean.Audit1_1.f2_upper
