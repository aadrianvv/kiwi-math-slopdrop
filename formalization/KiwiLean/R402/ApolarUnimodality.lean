import KiwiLean.R402.ApolarUnimodalityClosedField
import KiwiLean.R401.ApolarMonomialMatrix
import KiwiLean.R401.GenericRankOpen
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# R402 over the original characteristic-zero field

Passing to the algebraic closure does not change any of the Hilbert
entries: each is the rank of its actual homogeneous monomial trace
matrix. An injective coefficient map preserves and reflects each
nonzero square minor. This gives the source statement over the
original field, not just one with algebraic closure as a premise.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 500000

namespace KiwiLean.R402.ApolarUnimodality

open scoped BigOperators
open Matrix Module
open R401.ApolarTrace R401.ApolarAlgebra R401.ApolarMonomialMatrix R401.ColexRealizationShadow
open R401.InverseSystemQuotient R401.GenericRankOpen R401.PencilNecessity R401.KernelSection
open R402.ApolarChartFamily

noncomputable section

variable {K L : Type*} [Field K] [Field L] {σ : Type*} [Fintype σ]

theorem rank_map_of_injective {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n K) (φ : K →+* L) (injective : Function.Injective φ) :
    (M.map φ).rank = M.rank := by
  classical
  apply le_antisymm
  · obtain ⟨rows,cols,minor⟩ := exists_rank_minor (M.map φ)
    have matchDet : φ (M.submatrix rows cols).det = ((M.map φ).submatrix rows cols).det :=
      φ.map_det _
    have originalDet : (M.submatrix rows cols).det ≠ 0 := by
      intro zero
      apply minor
      rw [← matchDet, zero, map_zero]
    have rankOriginal := Matrix.rank_submatrix_le M rows cols
    rw [Matrix.rank_of_det_ne_zero originalDet,Fintype.card_fin] at rankOriginal
    exact rankOriginal
  · obtain ⟨rows,cols,minor⟩ := exists_rank_minor M
    have matchDet : φ (M.submatrix rows cols).det = ((M.map φ).submatrix rows cols).det :=
      φ.map_det _
    have extendDet : ((M.map φ).submatrix rows cols).det ≠ 0 := by
      rw [← matchDet, ← map_zero φ]
      exact injective.ne minor
    have rankExtend := Matrix.rank_submatrix_le (M.map φ) rows cols
    rw [Matrix.rank_of_det_ne_zero extendDet,Fintype.card_fin] at rankExtend
    exact rankExtend

def coefficientExtension (φ : K →+* L) {d : ℕ} (top : H σ K d →ₗ[K] K) :
    H σ L d →ₗ[L] L :=
  traceFromValues (fun a => φ (top (homogeneousBasis d a)))

theorem coefficientExtension_nonzero (φ : K →+* L) (injective : Function.Injective φ)
    {d : ℕ} (top : H σ K d →ₗ[K] K) (nonzero : top ≠ 0) :
    coefficientExtension φ top ≠ 0 := by
  intro zero
  apply nonzero
  apply (homogeneousBasis d).ext
  intro a
  have h := DFunLike.congr_fun zero (homogeneousBasis d a)
  change coefficientExtension φ top (homogeneousBasis d a) = 0 at h
  rw [coefficientExtension, traceFromValues_on_basis, ← map_zero φ] at h
  exact injective h

/-- Actual degree-r finrank is independent of the coefficient
extension. This is a matrix rank identity, not a new Gorenstein
realization theorem or an assumed equality of Hilbert entries. -/
theorem coefficientExtension_finrank (φ : K →+* L) (injective : Function.Injective φ)
    {d r : ℕ} (top : H σ K d →ₗ[K] K) (within : r ≤ d) :
    finrank L (quotientPiece (apolarIdeal (coefficientExtension φ top)) r) =
      finrank K (quotientPiece (apolarIdeal top) r) := by
  let values : Exponent σ d → K := fun a => top (homogeneousBasis d a)
  have original : traceFromValues values = top := by
    apply (homogeneousBasis d).ext
    exact fun a => traceFromValues_on_basis values a
  have matrix : traceMatrix within (fun a => φ (values a)) = (traceMatrix within values).map φ := rfl
  calc
    _ = (traceMatrix within (fun a => φ (values a))).rank :=
      apolar_quotientPiece_eq_traceMatrix_rank within _
    _ = (traceMatrix within values).rank := by rw [matrix,rank_map_of_injective _ φ injective]
    _ = _ := by
      have eq := (apolar_quotientPiece_eq_traceMatrix_rank within values).symm
      rwa [original] at eq

variable [CharZero K]

/-- R402 in its four-variable apolar presentation over any
characteristic-zero field: the Hilbert function peaks at d/2.
Both inequalities concern the original, not extended, quotient. -/
theorem apolar_hilbert_unimodal_at_midpoint {d : ℕ} (top : H Vars K d →ₗ[K] K) (nonzero : top ≠ 0) :
    (∀ i j, i ≤ j → j ≤ d/2 →
      finrank K (quotientPiece (apolarIdeal top) i) ≤ finrank K (quotientPiece (apolarIdeal top) j)) ∧
    (∀ i j, d/2 ≤ i → i ≤ j → j ≤ d →
      finrank K (quotientPiece (apolarIdeal top) j) ≤ finrank K (quotientPiece (apolarIdeal top) i)) := by
  let φ := algebraMap K (AlgebraicClosure K)
  have injective : Function.Injective φ := φ.injective
  let G := coefficientExtension φ top
  have ordered := ApolarUnimodalityClosedField.apolar_hilbert_unimodal d G
    (coefficientExtension_nonzero φ injective top nonzero)
  have rankEq (l : ℕ) (inside : l ≤ d) :
      finrank (AlgebraicClosure K) (quotientPiece (apolarIdeal G) l) =
        finrank K (quotientPiece (apolarIdeal top) l) :=
    coefficientExtension_finrank φ injective top inside
  refine ⟨?_,?_⟩
  · intro i j ij hj
    have monotone := ordered.1 i j ij (by omega)
    rwa [rankEq i (by omega),rankEq j (by omega)] at monotone
  · intro i j hi ij hj
    have monotoneSame {a b : ℕ} (ab : a ≤ b) (bd : b ≤ d) (half : d ≤ 2*a) :
        finrank K (quotientPiece (apolarIdeal top) b) ≤ finrank K (quotientPiece (apolarIdeal top) a) := by
      have le := ordered.2 a b ab bd half
      rwa [rankEq a (ab.trans bd),rankEq b bd] at le
    by_cases upper : d ≤ 2*i
    · exact monotoneSame ij hj upper
    · by_cases same : i = j
      · subst j
        exact le_rfl
      · have mirror := monotoneSame (a := d-i) (b := j) (by omega) hj (by omega)
        have midEq : finrank K (quotientPiece (apolarIdeal top) (d-i)) =
            finrank K (quotientPiece (apolarIdeal top) i) := by
          simpa only [grade_finrank] using grade_symmetry top (ij.trans hj)
        rwa [midEq] at mirror

end

end KiwiLean.R402.ApolarUnimodality
