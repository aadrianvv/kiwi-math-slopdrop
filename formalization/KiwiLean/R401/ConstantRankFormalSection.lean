module

public import KiwiLean.R401.ConstantRankKernelSection
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-!
# R401: the full Taylor series of the regular rational section

The denominator selected by the pivot construction has an invertible
constant coefficient. It is therefore invertible in the power-series
ring. This yields an actual formal kernel family to all orders, not
just the previously constructed first jet.
-/

namespace KiwiLean.R401.KernelSection

open scoped Polynomial PowerSeries
open Matrix

noncomputable section

variable {K m n : Type*} [Field K]

namespace RegularKernelSection

variable [Fintype n] {A : Matrix m n K[X]} {v0 : n → K}

/-- Expand the regular rational function at the base point t=0 using
the inverse of its denominator in the formal power-series ring. -/
def series (S : RegularKernelSection A v0) : n → PowerSeries K :=
  fun j => (S.denom : PowerSeries K)⁻¹ * (S.numerator j : PowerSeries K)

theorem series_cleared (S : RegularKernelSection A v0) (j : n) :
    (S.denom : PowerSeries K) * S.series j = (S.numerator j : PowerSeries K) := by
  have unitAtZero : PowerSeries.constantCoeff (S.denom : PowerSeries K) ≠ 0 :=
    S.denom_nonzero_at_zero
  rw [series, ← mul_assoc, PowerSeries.mul_inv_cancel _ unitAtZero, one_mul]

theorem series_coeff_zero (S : RegularKernelSection A v0) (j : n) :
    PowerSeries.coeff 0 (S.series j) = v0 j := by
  have initial := congrFun S.prescribed_value j
  change (S.numerator j).coeff 0 = S.denom.coeff 0 * v0 j at initial
  rw [series, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
    Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe, initial, ← mul_assoc,
    inv_mul_cancel₀ S.denom_nonzero_at_zero, one_mul]

theorem series_coeff_one (S : RegularKernelSection A v0) (j : n) :
    PowerSeries.coeff 1 (S.series j) = S.linearTerm j := by
  have eq := congrArg (PowerSeries.coeff (R := K) 1) (S.series_cleared j)
  rw [PowerSeries.coeff_one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (S.series j),
    S.series_coeff_zero, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.constantCoeff_coe] at eq
  apply mul_left_cancel₀ S.denom_nonzero_at_zero
  change S.denom.coeff 0 * PowerSeries.coeff 1 (S.series j) =
    S.denom.coeff 0 * ((S.denom.coeff 0)⁻¹ *
      ((S.numerator j).coeff 1 - S.denom.coeff 1 * v0 j))
  rw [← mul_assoc (S.denom.coeff 0) (S.denom.coeff 0)⁻¹, mul_inv_cancel₀ S.denom_nonzero_at_zero, one_mul]
  linear_combination eq

theorem series_in_kernel (S : RegularKernelSection A v0) :
    A.map (Polynomial.coeToPowerSeries.ringHom : K[X] →+* PowerSeries K) *ᵥ S.series = 0 := by
  let E : K[X] →+* PowerSeries K := Polynomial.coeToPowerSeries.ringHom
  have numeratorZero : A.map E *ᵥ (E ∘ S.numerator) = 0 := by
    funext i
    rw [← E.map_mulVec, S.numerator_in_kernel]
    exact E.map_zero
  change A.map E *ᵥ ((S.denom : PowerSeries K)⁻¹ • (E ∘ S.numerator)) = 0
  rw [Matrix.mulVec_smul, numeratorZero, smul_zero]

end RegularKernelSection

/-- At the rank-maximal base point, every kernel value has a formal
power-series lift of all orders, through exactly that value. -/
theorem exists_formal_kernel_section [Fintype m] [Fintype n]
    (A : Matrix m n K[X])
    (constantRank : (fractionMatrix A).rank ≤ (matrixCoeff A 0).rank)
    (v0 : n → K) (kernelAtZero : matrixCoeff A 0 *ᵥ v0 = 0) :
    ∃ v : n → PowerSeries K,
      A.map (Polynomial.coeToPowerSeries.ringHom : K[X] →+* PowerSeries K) *ᵥ v = 0 ∧
        ∀ j, PowerSeries.coeff 0 (v j) = v0 j := by
  obtain ⟨S⟩ := exists_regular_kernel_section A constantRank v0 kernelAtZero
  exact ⟨S.series, S.series_in_kernel, S.series_coeff_zero⟩

end

end KiwiLean.R401.KernelSection
