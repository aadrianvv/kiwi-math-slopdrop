module

public import KiwiLean.R402.ActualChartMoments
public import KiwiLean.R402.MixedJetActualTrace

@[expose] public section

/-!
# R402 (8): the exact affine allowance for the mixed tests

The actual surface factor carries the part at infinity. Its affine
graph degree is lower than its homogeneous degree by that part.
The remaining factors are bounded by their genuine homogeneous
degree. Consequently every precise Eq.(8) product falls within
the degree on which the finite Hermite formula recovers the
ambient trace.
-/

set_option autoImplicit false

namespace KiwiLean.R402.MixedAffineTestBudget

open scoped BigOperators
open MvPolynomial Finset
open R401.ApolarTrace
open GrassmannianSquareZero ApolarChartFamily GraphBinaryRestriction
open FixedProjectiveEquation ActualChartMoments
open MixedJetDifferential MixedJetProjection MixedJetLeadingTerm MixedJetChartSubstitution MixedJetActualTrace
open TransverseSubstitution

noncomputable section

variable {K : Type*} [Field K]

theorem mixed_test_affine_bound [Infinite K] {s k d l p h : ℕ}
    (base : Chart → K) (t : Fin s → K) (m : Fin s → ℕ) (r : ℕ) (P : H Vars K p)
    (grade : d + (l+r) + p + ∑ j, (r + m j) = k) (surface : (projectiveRead P.val).natDegree + h ≤ p)
    (H₀ : Grade K d) (Q : Grade K (l+r)) :
    (projectiveRead (mixedAmbientGradeTest base t m r P grade H₀ Q).val).natDegree ≤ k-h := by
  have leftBound := projectiveRead_degree_le (includeDegree d H₀)
  have gradeQ : (centeredRight base Q).IsHomogeneous (l+r) := by
    simpa only [centeredRight,one_mul] using (show Q.val.IsHomogeneous (l+r) from Q.property).aeval _
      (fun j => (chartCutForm base j).property)
  have rightBound := projectiveRead_degree_le (⟨centeredRight base Q,gradeQ⟩ : H Vars K (l+r))
  have productGrade :
      (∏ i, (X (Sum.inl (1 : Fin 2)) - C (t i) * X (Sum.inl (0 : Fin 2))) ^ (r + m i) :
        MvPolynomial Vars K).IsHomogeneous (∑ i, (r + m i)) := by
    apply IsHomogeneous.prod
    intro j _
    have this := (isHomogeneous_X K (Sum.inl (1 : Fin 2) : Vars)).sub
      (isHomogeneous_C_mul_X (t j) (Sum.inl (0 : Fin 2) : Vars))
    simpa only [one_mul] using this.pow (r + m j)
  have productBound := projectiveRead_degree_le (⟨_,productGrade⟩ : H Vars K (∑ i, (r + m i)))
  change (projectiveRead (mixedAmbientTest base t m r H₀ Q P)).natDegree ≤ k-h
  rw [mixedAmbientTest,map_mul,map_mul,map_mul]
  have limited := Polynomial.natDegree_mul_le
    (p := projectiveRead (includeBinary H₀.val) * projectiveRead (centeredRight base Q) * projectiveRead P.val)
    (q := projectiveRead (∏ i, (X (Sum.inl (1 : Fin 2)) -
      C (t i) * X (Sum.inl (0 : Fin 2))) ^ (r + m i)))
  apply limited.trans
  have three := Polynomial.natDegree_mul_le
    (p := projectiveRead (includeBinary H₀.val) * projectiveRead (centeredRight base Q)) (q := projectiveRead P.val)
  have two := Polynomial.natDegree_mul_le
    (p := projectiveRead (includeBinary H₀.val)) (q := projectiveRead (centeredRight base Q))
  change (projectiveRead (includeBinary H₀.val)).natDegree ≤ d at leftBound
  change (projectiveRead (centeredRight base Q)).natDegree ≤ l+r at rightBound
  change (projectiveRead (∏ i, (X (Sum.inl (1 : Fin 2)) -
    C (t i) * X (Sum.inl (0 : Fin 2))) ^ (r + m i))).natDegree ≤ ∑ i, (r + m i) at productBound
  omega

/-- The actual nonzero transverse derivative excludes membership in
the two-dimensional evaluation span used by the rank argument. -/
theorem outside_row_span_of_nonzero (t : K) (l : Fin 2 × Fin 2 → K)
    (nonzero : transverseDirection ![1,t] l ≠ 0) :
    ¬ ∃ a c : K, matrixLinear l = C a * rowLinear ![1,t] 0 + C c * rowLinear ![1,t] 1 := by
  rintro ⟨a,c,eq⟩
  classical
  have e00 := congrArg (MvPolynomial.eval (Pi.single ((0,0) : Fin 2 × Fin 2) (1 : K))) eq
  have e01 := congrArg (MvPolynomial.eval (Pi.single ((0,1) : Fin 2 × Fin 2) (1 : K))) eq
  have e10 := congrArg (MvPolynomial.eval (Pi.single ((1,0) : Fin 2 × Fin 2) (1 : K))) eq
  have e11 := congrArg (MvPolynomial.eval (Pi.single ((1,1) : Fin 2 × Fin 2) (1 : K))) eq
  have l00 : l (0,0) = a := by
    simpa [matrixLinear,rowLinear,Pi.single_apply] using e00
  have l01 : l (0,1) = a*t := by
    simpa [matrixLinear,rowLinear,Pi.single_apply] using e01
  have l10 : l (1,0) = c := by
    simpa [matrixLinear,rowLinear,Pi.single_apply] using e10
  have l11 : l (1,1) = c*t := by
    simpa [matrixLinear,rowLinear,Pi.single_apply] using e11
  apply nonzero
  funext j
  fin_cases j <;> simp [transverseDirection,l00,l01,l10,l11,mul_comm]

end

end KiwiLean.R402.MixedAffineTestBudget
