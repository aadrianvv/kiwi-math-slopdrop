module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

@[expose] public section

/-!
# R401: a regular kernel section from constant rank

The step in `results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md`,
Sections 2 and 3, is local linear algebra. For a polynomial family A(t),
choose a pivot minor P(t) nonzero at the base point. Given v in the kernel
at zero, correct the constant vector v in the pivot columns. Use the
adjugate so the correction has one common denominator det P(t). The rank
bound shows there is no further independent row equation.
-/

namespace KiwiLean.R401.KernelSection

open scoped Polynomial
open Matrix Polynomial

noncomputable section

variable {K ι m n : Type*} [Field K]
variable [Fintype n]

/-- Insert a vector into the selected columns (summing if the column map
is not injective). A nonzero pivot will ensure independent columns. -/
def pivotPush [Fintype ι] [DecidableEq n] {R : Type*} [Semiring R]
    (cols : ι → n) (v : ι → R) : n → R :=
  ((1 : Matrix n n R).submatrix id cols) *ᵥ v

theorem mulVec_pivotPush [Fintype ι] [DecidableEq n] {R : Type*} [Semiring R]
    (A : Matrix m n R) (rows : ι → m) (cols : ι → n) (v : ι → R) :
    (A *ᵥ pivotPush cols v) ∘ rows = (A.submatrix rows cols) *ᵥ v := by
  rw [pivotPush, Matrix.mulVec_mulVec]
  change ((A * (1 : Matrix n n R).submatrix (Equiv.refl n) cols) *ᵥ v) ∘ rows =
    A.submatrix rows cols *ᵥ v
  rw [Matrix.mul_submatrix_one]
  rfl

/-- Under the rank bound, projection to the pivot rows is injective on the
image of the matrix: its surjectivity follows by solving the pivot block. -/
theorem eq_zero_of_pivot_rows [Fintype m] [Fintype ι] [DecidableEq ι] [DecidableEq n]
    (A : Matrix m n K) (rows : ι → m) (cols : ι → n)
    (pivot : (A.submatrix rows cols).det ≠ 0) (rankBound : A.rank ≤ Fintype.card ι)
    (v : n → K) (pivotRowsZero : (A *ᵥ v) ∘ rows = 0) : A *ᵥ v = 0 := by
  let L := A.mulVecLin
  let project : LinearMap.range L →ₗ[K] (ι → K) :=
    (LinearMap.funLeft K K rows).comp (LinearMap.range L).subtype
  have surjectiveProjection : Function.Surjective project := by
    intro w
    let P := A.submatrix rows cols
    let z := pivotPush cols (P⁻¹ *ᵥ w)
    refine ⟨⟨A *ᵥ z, ⟨z, rfl⟩⟩, ?_⟩
    change (A *ᵥ pivotPush cols (P⁻¹ *ᵥ w)) ∘ rows = w
    rw [mulVec_pivotPush, show A.submatrix rows cols = P from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr pivot), Matrix.one_mulVec]
  have dimension : Module.finrank K (LinearMap.range L) = Module.finrank K (ι → K) := by
    apply le_antisymm _ (LinearMap.finrank_le_finrank_of_surjective surjectiveProjection)
    rw [Module.finrank_fintype_fun_eq_card]
    exact rankBound
  have injectiveProjection : Function.Injective project :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mpr surjectiveProjection
  let w : LinearMap.range L := ⟨A *ᵥ v, ⟨v, rfl⟩⟩
  have imageZero : w = 0 := injectiveProjection (by
    rw [map_zero]
    exact pivotRowsZero)
  exact congrArg Subtype.val imageZero

/-- Select a basis of the row span from the actual rows, reindexed by
the matrix rank. -/
private theorem independent_row_indices [Fintype m] (A : Matrix m n K) {r : ℕ}
    (rank_eq : A.rank = r) :
    ∃ rows : Fin r → m, LinearIndependent K (A.row ∘ rows) := by
  subst r
  obtain ⟨J, select, selectInj, spanEq, independent⟩ :=
    exists_linearIndependent' K A.row
  have _ : Finite J := Finite.of_injective select selectInj
  let _ : Fintype J := Fintype.ofFinite J
  have count : Fintype.card J = A.rank := by
    calc
      _ = Module.finrank K (Submodule.span K (Set.range (A.row ∘ select))) :=
        (finrank_span_eq_card independent).symm
      _ = A.rank := by rw [spanEq, Matrix.rank_eq_finrank_span_row]
  let e : Fin A.rank ≃ J := (Fintype.equivFinOfCardEq count).symm
  exact ⟨select ∘ e, independent.comp e e.injective⟩

/-- A rank-size minor is invertible: select independent rows first,
then independent columns of the restricted matrix. -/
theorem exists_rank_minor [Fintype m] (A : Matrix m n K) :
    ∃ (rows : Fin A.rank → m) (cols : Fin A.rank → n), (A.submatrix rows cols).det ≠ 0 := by
  classical
  obtain ⟨rows, independentRows⟩ := independent_row_indices A rfl
  let B := A.submatrix rows id
  have bRows : LinearIndependent K B.row := independentRows
  have bRank : B.rank = A.rank := by
    rw [bRows.rank_matrix, Fintype.card_fin]
  have btRank : Bᵀ.rank = A.rank := (Matrix.rank_transpose B).trans bRank
  obtain ⟨cols, independentCols⟩ := independent_row_indices Bᵀ btRank
  let P := A.submatrix rows cols
  have ptRows : LinearIndependent K Pᵀ.row := independentCols
  have pRank : P.rank = Fintype.card (Fin A.rank) :=
    (Matrix.rank_transpose P).symm.trans ptRows.rank_matrix
  have pSurj : Function.Surjective P.mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr pRank
  exact ⟨rows, cols,
    ((Matrix.isUnit_iff_isUnit_det P).mp (Matrix.mulVec_surjective_iff_isUnit.mp pSurj)).ne_zero⟩

/-- Entrywise coefficient matrix at the indicated power of the parameter. -/
def matrixCoeff (A : Matrix m n K[X]) (k : ℕ) : Matrix m n K :=
  fun i j => (A i j).coeff k

def vectorCoeff (v : n → K[X]) (k : ℕ) : n → K := fun i => (v i).coeff k

def fractionMatrix (A : Matrix m n K[X]) : Matrix m n (RatFunc K) :=
  A.map (algebraMap K[X] (RatFunc K))

/-- Specialize the parameter to an actual field element. -/
def matrixEval (A : Matrix m n K[X]) (t : K) : Matrix m n K :=
  A.map (Polynomial.evalRingHom t)

omit [Fintype n] in
theorem matrixEval_zero (A : Matrix m n K[X]) :
    matrixEval A 0 = matrixCoeff A 0 := by
  ext i j
  exact (Polynomial.coeff_zero_eq_eval_zero (A i j)).symm

/-- A nonzero minor at a point is nonzero as a rational function. Thus
specialization cannot give a higher rank than the generic matrix. -/
theorem rank_at_point_le_generic [Fintype m] (A : Matrix m n K[X]) (t : K) :
    (matrixEval A t).rank ≤ (fractionMatrix A).rank := by
  classical
  obtain ⟨rows, cols, pivot⟩ := exists_rank_minor (matrixEval A t)
  let P := A.submatrix rows cols
  let Q : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  have nonzero : P.det ≠ 0 := by
    change ((Polynomial.evalRingHom t).mapMatrix P).det ≠ 0 at pivot
    rw [← (Polynomial.evalRingHom t).map_det] at pivot
    intro hp
    exact pivot (by rw [hp, map_zero])
  have fracPivot : ((fractionMatrix A).submatrix rows cols).det ≠ 0 := by
    change (Q.mapMatrix P).det ≠ 0
    rw [← Q.map_det]
    intro hQ
    apply nonzero
    apply RatFunc.algebraMap_injective K
    change Q P.det = Q 0
    rw [hQ, map_zero]
  calc
    (matrixEval A t).rank = ((fractionMatrix A).submatrix rows cols).rank := by
      rw [Matrix.rank_of_det_ne_zero fracPivot, Fintype.card_fin]
    _ ≤ (fractionMatrix A).rank := Matrix.rank_submatrix_le (fractionMatrix A) rows cols

/-- A generic-rank minor stays at exactly that rank throughout its
nonvanishing locus. -/
theorem rank_at_point_eq_of_pivot [Fintype m] [Fintype ι] [DecidableEq ι]
    (A : Matrix m n K[X]) (rows : ι → m) (cols : ι → n)
    (rankBound : (fractionMatrix A).rank ≤ Fintype.card ι)
    (t : K) (pivot : ((matrixEval A t).submatrix rows cols).det ≠ 0) :
    (matrixEval A t).rank = (fractionMatrix A).rank := by
  apply le_antisymm (rank_at_point_le_generic A t)
  calc
    _ ≤ Fintype.card ι := rankBound
    _ = ((matrixEval A t).submatrix rows cols).rank := (Matrix.rank_of_det_ne_zero pivot).symm
    _ ≤ _ := Matrix.rank_submatrix_le _ _ _

theorem vectorCoeff_mulVec_zero (A : Matrix m n K[X]) (v : n → K[X]) :
    vectorCoeff (A *ᵥ v) 0 = matrixCoeff A 0 *ᵥ vectorCoeff v 0 := by
  funext i
  exact (Polynomial.constantCoeff (R := K)).map_mulVec A v i

theorem vectorCoeff_mulVec_one (A : Matrix m n K[X]) (v : n → K[X]) :
    vectorCoeff (A *ᵥ v) 1 =
      matrixCoeff A 0 *ᵥ vectorCoeff v 1 + matrixCoeff A 1 *ᵥ vectorCoeff v 0 := by
  funext i
  simp only [vectorCoeff, matrixCoeff, Matrix.mulVec, dotProduct, Polynomial.finsetSum_coeff,
    Polynomial.mul_coeff_one, Finset.sum_add_distrib, Pi.add_apply]

/-- A common-denominator certificate for a rational kernel section regular at
zero. Its value at zero is exactly the prescribed vector. -/
structure RegularKernelSection (A : Matrix m n K[X]) (v0 : n → K) where
  denom : K[X]
  numerator : n → K[X]
  denom_nonzero_at_zero : denom.coeff 0 ≠ 0
  numerator_in_kernel : A *ᵥ numerator = 0
  prescribed_value : vectorCoeff numerator 0 = denom.coeff 0 • v0

/-- Cramer's rule with the constant base vector as a starting point.
The correction cancels the pivot rows; the rank bound cancels the rest. -/
def regularKernelSectionOfPivot [Fintype m] [Fintype ι] [DecidableEq ι] [DecidableEq n]
    (A : Matrix m n K[X]) (rows : ι → m) (cols : ι → n)
    (rankBound : (fractionMatrix A).rank ≤ Fintype.card ι)
    (pivotAtZero : ((matrixCoeff A 0).submatrix rows cols).det ≠ 0)
    (v0 : n → K) (kernelAtZero : matrixCoeff A 0 *ᵥ v0 = 0) :
    RegularKernelSection A v0 := by
  let Q : K[X] →+* (RatFunc K) := algebraMap K[X] (RatFunc K)
  let P := A.submatrix rows cols
  let denom := P.det
  let constants : n → K[X] := Polynomial.C ∘ v0
  let residual : ι → K[X] := (A *ᵥ constants) ∘ rows
  let correction := pivotPush cols (P.adjugate *ᵥ residual)
  let numerator := denom • constants - correction
  have denom_nonzero : denom.coeff 0 ≠ 0 := by
    change ((Polynomial.constantCoeff (R := K)).mapMatrix P).det ≠ 0 at pivotAtZero
    rwa [← (Polynomial.constantCoeff (R := K)).map_det] at pivotAtZero
  have clearedPivotRows : (A *ᵥ numerator) ∘ rows = 0 := by
    rw [show numerator = denom • constants - correction from rfl,
      Matrix.mulVec_sub, Matrix.mulVec_smul]
    change denom • residual - (A *ᵥ pivotPush cols (P.adjugate *ᵥ residual)) ∘ rows = 0
    rw [mulVec_pivotPush, show A.submatrix rows cols = P from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have fracPivot : ((fractionMatrix A).submatrix rows cols).det ≠ 0 := by
    change (Q.mapMatrix P).det ≠ 0
    rw [← Q.map_det]
    intro hQ
    have hz : P.det = 0 := RatFunc.algebraMap_injective K (by
      change Q P.det = Q 0
      rw [hQ, map_zero])
    exact denom_nonzero (by rw [show denom = P.det from rfl, hz, Polynomial.coeff_zero])
  have genericPivotRows : (fractionMatrix A *ᵥ (Q ∘ numerator)) ∘ rows = 0 := by
    funext i
    change (A.map Q *ᵥ (Q ∘ numerator)) (rows i) = 0
    rw [← Q.map_mulVec]
    have h := congrFun clearedPivotRows i
    change (A *ᵥ numerator) (rows i) = 0 at h
    rw [h, map_zero]
  have genericZero : fractionMatrix A *ᵥ (Q ∘ numerator) = 0 :=
    eq_zero_of_pivot_rows (fractionMatrix A) rows cols fracPivot rankBound _
      genericPivotRows
  have clearedEquation : A *ᵥ numerator = 0 := by
    funext i
    apply RatFunc.algebraMap_injective K
    change Q ((A *ᵥ numerator) i) = Q 0
    rw [Q.map_mulVec, Q.map_zero]
    exact congrFun genericZero i
  have constantsValue : vectorCoeff constants 0 = v0 := by
    funext i
    exact Polynomial.coeff_C_zero
  have residualValue : vectorCoeff residual 0 = 0 := by
    change (vectorCoeff (A *ᵥ constants) 0) ∘ rows = 0
    rw [vectorCoeff_mulVec_zero, constantsValue, kernelAtZero]
    rfl
  have correctionValue : vectorCoeff correction 0 = 0 := by
    unfold correction pivotPush
    rw [vectorCoeff_mulVec_zero, vectorCoeff_mulVec_zero, residualValue, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  refine ⟨denom, numerator, denom_nonzero, clearedEquation, ?_⟩
  funext j
  change (denom * constants j - correction j).coeff 0 = denom.coeff 0 * v0 j
  rw [Polynomial.coeff_sub, Polynomial.mul_coeff_zero]
  change denom.coeff 0 * vectorCoeff constants 0 j - vectorCoeff correction 0 j =
    denom.coeff 0 * v0 j
  rw [constantsValue, correctionValue]
  exact sub_zero _

/-- At every base point of full generic rank, a prescribed kernel
value extends to a rational kernel section regular at that point
(the coordinate is translated so that the base point is zero). -/
theorem exists_regular_kernel_section [Fintype m]
    (A : Matrix m n K[X])
    (constantRank : (fractionMatrix A).rank ≤ (matrixCoeff A 0).rank)
    (v0 : n → K) (kernelAtZero : matrixCoeff A 0 *ᵥ v0 = 0) :
    Nonempty (RegularKernelSection A v0) := by
  classical
  obtain ⟨rows, cols, pivot⟩ := exists_rank_minor (matrixCoeff A 0)
  have sizeBound : (fractionMatrix A).rank ≤ Fintype.card (Fin (matrixCoeff A 0).rank) := by
    rw [Fintype.card_fin]
    exact constantRank
  exact ⟨regularKernelSectionOfPivot A rows cols sizeBound pivot v0 kernelAtZero⟩

namespace RegularKernelSection

variable {A : Matrix m n K[X]} {v0 : n → K}

/-- The actual rational vector represented by the certificate. -/
def rational (S : RegularKernelSection A v0) : n → (RatFunc K) :=
  fun j => algebraMap K[X] (RatFunc K) (S.numerator j) / algebraMap K[X] (RatFunc K) S.denom

theorem rational_in_kernel (S : RegularKernelSection A v0) :
    fractionMatrix A *ᵥ S.rational = 0 := by
  let Q : K[X] →+* (RatFunc K) := algebraMap K[X] (RatFunc K)
  have genericZero : fractionMatrix A *ᵥ (Q ∘ S.numerator) = 0 := by
    funext i
    change (A.map Q *ᵥ (Q ∘ S.numerator)) i = 0
    rw [← Q.map_mulVec, S.numerator_in_kernel]
    exact Q.map_zero
  have shape : S.rational = (Q S.denom)⁻¹ • (Q ∘ S.numerator) := by
    funext j
    change Q (S.numerator j) / Q S.denom = (Q S.denom)⁻¹ * Q (S.numerator j)
    rw [div_eq_mul_inv, mul_comm]
  rw [shape, Matrix.mulVec_smul, genericZero, smul_zero]

/-- Values of the kernel section on the locus where its denominator
does not vanish. -/
def valueAt (S : RegularKernelSection A v0) (t : K) : n → K :=
  fun i => (S.numerator i).eval t / S.denom.eval t

theorem valueAt_in_kernel (S : RegularKernelSection A v0) (t : K) :
    matrixEval A t *ᵥ S.valueAt t = 0 := by
  let E := Polynomial.evalRingHom t
  have evaluated : matrixEval A t *ᵥ (E ∘ S.numerator) = 0 := by
    funext i
    change (A.map E *ᵥ (E ∘ S.numerator)) i = 0
    rw [← E.map_mulVec, S.numerator_in_kernel]
    exact E.map_zero
  have shape : S.valueAt t = (S.denom.eval t)⁻¹ • (E ∘ S.numerator) := by
    funext i
    change (S.numerator i).eval t / S.denom.eval t = (S.denom.eval t)⁻¹ * (S.numerator i).eval t
    rw [div_eq_mul_inv, mul_comm]
  rw [shape, Matrix.mulVec_smul, evaluated, smul_zero]

@[simp] theorem valueAt_zero (S : RegularKernelSection A v0) : S.valueAt 0 = v0 := by
  funext i
  have numeratorZero := congrFun S.prescribed_value i
  change (S.numerator i).coeff 0 = S.denom.coeff 0 * v0 i at numeratorZero
  rw [valueAt, ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
    numeratorZero, mul_comm, mul_div_cancel_right₀ _ S.denom_nonzero_at_zero]

/-- Linear Taylor coefficient of the regular rational section, using
the quotient rule at zero. -/
def linearTerm (S : RegularKernelSection A v0) : n → K :=
  (S.denom.coeff 0)⁻¹ • (vectorCoeff S.numerator 1 - S.denom.coeff 1 • v0)

theorem jet_kernel (S : RegularKernelSection A v0) :
    matrixCoeff A 0 *ᵥ v0 = 0 ∧
      matrixCoeff A 0 *ᵥ S.linearTerm + matrixCoeff A 1 *ᵥ v0 = 0 := by
  have constant : matrixCoeff A 0 *ᵥ vectorCoeff S.numerator 0 = 0 := by
    rw [← vectorCoeff_mulVec_zero, S.numerator_in_kernel]
    funext i
    exact Polynomial.coeff_zero _
  rw [S.prescribed_value, Matrix.mulVec_smul] at constant
  have killed : matrixCoeff A 0 *ᵥ v0 = 0 :=
    (smul_eq_zero.mp constant).resolve_left S.denom_nonzero_at_zero
  have linear : matrixCoeff A 0 *ᵥ vectorCoeff S.numerator 1 +
      matrixCoeff A 1 *ᵥ vectorCoeff S.numerator 0 = 0 := by
    rw [← vectorCoeff_mulVec_one, S.numerator_in_kernel]
    funext i
    exact Polynomial.coeff_zero _
  refine ⟨killed, ?_⟩
  calc
    _ = (S.denom.coeff 0)⁻¹ •
        (matrixCoeff A 0 *ᵥ vectorCoeff S.numerator 1 +
         matrixCoeff A 1 *ᵥ vectorCoeff S.numerator 0) := by
      rw [linearTerm, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
        killed, smul_zero, sub_zero, S.prescribed_value, Matrix.mulVec_smul,
        smul_add, smul_smul, inv_mul_cancel₀ S.denom_nonzero_at_zero, one_smul]
    _ = 0 := by rw [linear, smul_zero]

end RegularKernelSection

end

end KiwiLean.R401.KernelSection
