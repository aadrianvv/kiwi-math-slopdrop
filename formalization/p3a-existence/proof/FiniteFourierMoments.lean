import DiscFourierBound

namespace KiwiLean.P3a
open MeasureTheory AddCircle
open scoped BigOperators

theorem integral_circle_character (n : ℤ) :
    ∫ t : AddCircle (1:ℝ), fourier n t ∂haarAddCircle = if n=0 then (1:ℂ) else 0 := by
  have H := congrFun (fourierCoeff_fourier (T:=1) n) 0
  change (∫ t : AddCircle (1:ℝ), fourier (-0) t * fourier n t ∂haarAddCircle) = _ at H
  rw [neg_zero] at H
  simpa [fourier_zero,Pi.single_apply,eq_comm] using H

theorem prod_circle_characters {ι : Type*} (S : Finset ι) (j : ι→ℤ) (t : AddCircle (1:ℝ)) :
    (∏ i∈S,fourier (j i) t) = fourier (∑ i∈S,j i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,fourier_add]

theorem finite_fourier_moment_zero_sum (S : Finset ℤ) (a : ℤ→ℂ) (m : ℕ) :
    ∫ t : AddCircle (1:ℝ), (∑ n : S,a n * fourier n t)^m ∂haarAddCircle =
      ∑ j : Fin m→S, if (∑ i,(j i:ℤ))=0 then ∏ i,a (j i) else 0 := by
  classical
  simp_rw [Fintype.sum_pow,Finset.prod_mul_distrib,prod_circle_characters]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul,integral_circle_character]
    split <;> simp
  · intro j _
    exact (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

#print axioms finite_fourier_moment_zero_sum
end KiwiLean.P3a
