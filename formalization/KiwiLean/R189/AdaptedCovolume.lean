module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# R189: covolumes in adapted orthonormal coordinates

In this file a row of the matrix is a basis vector. The measured
coordinate spaces have their standard product Lebesgue volume. The row
hypothesis removes a vector along the peeling axis; the column hypothesis
cuts out the zero layer of a primitive dual normal. They are different
lattice operations, although the visible determinant factor is the same.

This is the adapted-coordinate calculation behind R189 `PROOF.md` §3
and `SMALL-PEELS.md` §2.2, not the existence of an adapted basis. Poisson
summation, the Tonelli interchange for the winding integral, and both
polynomial existence bounds remain outside the file.
-/

namespace KiwiLean.R189.AdaptedCovolume

open MeasureTheory Module LinearMap
open scoped InnerProductSpace

/-- The ℤ-span of the rows, in the coordinates in which the source proof
takes the projected covolume. -/
noncomputable def rowLattice {ι : Type*} (A : Matrix ι ι ℝ) : Submodule ℤ (ι → ℝ) :=
  Submodule.span ℤ (Set.range A)

/-- Keep all coordinates except zero. It is the orthogonal deletion of the
axis in the adapted coordinate system, and is also ℤ-linear. -/
def dropHead (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℤ] (Fin n → ℝ) where
  toFun x j := x j.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The height coordinate used to specify the zero layer. -/
def headCoordinate (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℤ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tailBlock {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := A.submatrix Fin.succ Fin.succ

private noncomputable def basisOfRows {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (nonsingular : A.det ≠ 0) : Basis ι ℝ (ι → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' (K := ℝ) (fun i => A i)
    (Matrix.linearIndependent_rows_of_det_ne_zero nonsingular)
    (Module.finrank_fintype_fun_eq_card ℝ).symm

private theorem coe_basisOfRows {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (nonsingular : A.det ≠ 0) : ⇑(basisOfRows A nonsingular) = A :=
  coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

/-- Nonsingularity gives a discrete subgroup and full real span. In
particular, applying this to the tail block really gives a lattice, not
just a subgroup to which a covolume expression was assigned. -/
theorem rowLattice_is_lattice {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (nonsingular : A.det ≠ 0) :
    DiscreteTopology (rowLattice A) ∧
      Submodule.span ℝ (rowLattice A : Set (ι → ℝ)) = ⊤ := by
  let b := basisOfRows A nonsingular
  have asRows : ⇑b = A := coe_basisOfRows A nonsingular
  have sameLattice : rowLattice A = Submodule.span ℤ (Set.range b) := by
    rw [rowLattice, asRows]
  rw [sameLattice]
  exact ⟨inferInstance, ZSpan.span_top b⟩

/-- Use Mathlib's fundamental domain of a genuine real basis to compute the
covolume of a nonsingular row span. This does not assign a fictitious
covolume to a non-discrete projected module. -/
theorem covolume_rowLattice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (nonsingular : A.det ≠ 0) :
    ZLattice.covolume (rowLattice A) = |A.det| := by
  let b := basisOfRows A nonsingular
  have asRows : ⇑b = A := coe_basisOfRows A nonsingular
  have volumeFormula :
      ZLattice.covolume (Submodule.span ℤ (Set.range b)) = |(Matrix.of b).det| := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (ZSpan.isAddFundamentalDomain b volume), ZSpan.volume_real_fundamentalDomain]
  have matrixOf : Matrix.of (fun i j => A i j) = A := by
    ext i j
    rfl
  simpa only [asRows, rowLattice, matrixOf] using volumeFormula

/-- Expanding the adapted first row gives the product of the axis factor
and the determinant of the projected rows. -/
theorem det_axis_row {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (alongAxis : ∀ j : Fin n, A 0 j.succ = 0) :
    A.det = A 0 0 * (tailBlock A).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [alongAxis, tailBlock]

/-- Expanding the height column gives the product of the height of the
value-one basis vector and the determinant of the zero layer. -/
theorem det_level_column {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (laterInPlane : ∀ i : Fin n, A i.succ 0 = 0) :
    A.det = A 0 0 * (tailBlock A).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [laterInPlane, tailBlock]

/-- In the first peel the whole lattice projects to the span of the tail
rows, since the distinguished row itself projects to zero. -/
theorem project_axis_row {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (alongAxis : ∀ j : Fin n, A 0 j.succ = 0) :
    (rowLattice A).map (dropHead n) = rowLattice (tailBlock A) := by
  rw [rowLattice, Submodule.map_span, rowLattice]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · have killed : dropHead n (A 0) = 0 := funext alongAxis
      rw [killed]
      exact zero_mem _
    · exact Submodule.subset_span (Set.mem_range_self j)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨A j.succ, ⟨j.succ, rfl⟩, rfl⟩

/-- In the second peel, a lattice point in the zero layer has first integer
coefficient zero. No condition is imposed on the tail of the first row. -/
theorem slice_level_column {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (heightNonzero : A 0 0 ≠ 0) (laterInPlane : ∀ i : Fin n, A i.succ 0 = 0) :
    rowLattice A ⊓ (headCoordinate n).ker =
      Submodule.span ℤ (Set.range fun i : Fin n => A i.succ) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨inLattice, inPlane⟩ := Submodule.mem_inf.mp hx
    obtain ⟨coeff, hxCoeff⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℤ).mp inLattice
    rw [Fin.sum_univ_succ] at hxCoeff
    have headSum := congrArg (fun y : Fin (n + 1) → ℝ => y 0) hxCoeff
    have xHeadZero : x 0 = 0 := inPlane
    have laterValues (i : Fin n) : (coeff i.succ • A i.succ) 0 = 0 := by
      rw [Pi.smul_apply, laterInPlane, smul_zero]
    have firstValue : (coeff 0 • A 0) 0 = 0 := by
      simpa only [Pi.add_apply, Finset.sum_apply, laterValues, Finset.sum_const_zero,
        add_zero, xHeadZero] using headSum
    have firstRowValue : (coeff 0 : ℝ) * A 0 0 = 0 := by
      simpa only [Pi.smul_apply, zsmul_eq_mul] using firstValue
    have firstCoeffZero : coeff 0 = 0 :=
      Int.cast_eq_zero.mp ((mul_eq_zero.mp firstRowValue).resolve_right heightNonzero)
    rw [firstCoeffZero, zero_smul, zero_add] at hxCoeff
    rw [← hxCoeff]
    exact Submodule.sum_mem _ (fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact Submodule.mem_inf.mpr ⟨Submodule.subset_span (Set.mem_range_self i.succ), laterInPlane i⟩

/-- Project the kernel of the height coordinate, not the entire lattice. -/
theorem project_level_slice {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (heightNonzero : A 0 0 ≠ 0) (laterInPlane : ∀ i : Fin n, A i.succ 0 = 0) :
    (rowLattice A ⊓ (headCoordinate n).ker).map (dropHead n) = rowLattice (tailBlock A) := by
  rw [slice_level_column A heightNonzero laterInPlane, Submodule.map_span, ← Set.range_comp]
  rfl

private theorem abs_det_factor {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (nonsingular : A.det ≠ 0) (factor : A.det = A 0 0 * (tailBlock A).det) :
    ZLattice.covolume (rowLattice (tailBlock A)) =
      ZLattice.covolume (rowLattice A) / |A 0 0| := by
  have nonzeroProduct : A 0 0 * (tailBlock A).det ≠ 0 := factor ▸ nonsingular
  have headNonzero := left_ne_zero_of_mul nonzeroProduct
  have tailNonzero := right_ne_zero_of_mul nonzeroProduct
  rw [covolume_rowLattice _ tailNonzero, covolume_rowLattice _ nonsingular, factor, abs_mul]
  field_simp [abs_ne_zero.mpr headNonzero]

/-- First peel in PROOF §3: in coordinates with the first vector of length a
on the peeling axis, projecting divides covolume by a. -/
theorem covolume_project_axis_row {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (nonsingular : A.det ≠ 0) (alongAxis : ∀ j : Fin n, A 0 j.succ = 0) :
    ZLattice.covolume ((rowLattice A).map (dropHead n)) =
      ZLattice.covolume (rowLattice A) / |A 0 0| := by
  rw [project_axis_row A alongAxis]
  exact abs_det_factor nonsingular (det_axis_row A alongAxis)

/-- General height version of the second peel. -/
theorem covolume_project_level_slice {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (nonsingular : A.det ≠ 0) (laterInPlane : ∀ i : Fin n, A i.succ 0 = 0) :
    ZLattice.covolume ((rowLattice A ⊓ (headCoordinate n).ker).map (dropHead n)) =
      ZLattice.covolume (rowLattice A) / |A 0 0| := by
  have factor := det_level_column A laterInPlane
  have nonzeroProduct : A 0 0 * (tailBlock A).det ≠ 0 := factor ▸ nonsingular
  rw [project_level_slice A (left_ne_zero_of_mul nonzeroProduct) laterInPlane]
  exact abs_det_factor nonsingular factor

/-- In the matched second peel the value-one point has height 1/‖w‖, so the
covolume of the zero layer is the input covolume multiplied by ‖w‖. -/
theorem covolume_primitive_normal_slice {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (nonsingular : A.det ≠ 0) (laterInPlane : ∀ i : Fin n, A i.succ 0 = 0)
    {normalLength : ℝ} (normalPositive : 0 < normalLength) (height : A 0 0 = normalLength⁻¹) :
    ZLattice.covolume ((rowLattice A ⊓ (headCoordinate n).ker).map (dropHead n)) =
      ZLattice.covolume (rowLattice A) * normalLength := by
  rw [covolume_project_level_slice A nonsingular laterInPlane, height, abs_inv,
    abs_of_pos normalPositive, div_inv_eq_mul]

section OrthonormalTransport

variable {ι E : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Row i records the vector b i in the chosen orthonormal frame. -/
noncomputable def orthonormalRows (frame : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E) :
    Matrix ι ι ℝ := Matrix.transpose (frame.toBasis.toMatrix b)

theorem orthonormalRows_apply (frame : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E)
    (i j : ι) : orthonormalRows frame b i j = frame.toBasis.repr (b i) j := rfl

variable [DecidableEq ι]

theorem orthonormalRows_nonsingular (frame : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E) :
    (orthonormalRows frame b).det ≠ 0 := by
  rw [orthonormalRows, Matrix.det_transpose, ← Basis.det_apply]
  exact (frame.toBasis.isUnit_det b).ne_zero

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The covolume used in the adapted-coordinate calculation is the original
Euclidean covolume: an orthonormal frame has a unit-volume domain. -/
theorem covolume_orthonormal_coordinates (frame : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E) :
    ZLattice.covolume (rowLattice (orthonormalRows frame b)) =
      ZLattice.covolume (Submodule.span ℤ (Set.range b)) := by
  have frameVolume : volume.real (ZSpan.fundamentalDomain frame.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped frame.toBasis volume),
      measureReal_def]
    change (volume (parallelepiped frame)).toReal = 1
    rw [frame.volume_parallelepiped, ENNReal.toReal_one]
  rw [covolume_rowLattice _ (orthonormalRows_nonsingular frame b),
    ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain b volume),
    ZSpan.measureReal_fundamentalDomain b volume frame.toBasis, frameVolume, mul_one,
    orthonormalRows, Matrix.det_transpose, Basis.det_apply]

/-- The same normalization for the coordinates of an actual ℤ-basis of L. -/
theorem covolume_zlattice_basis_coordinates (frame : OrthonormalBasis ι ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L) :
    ZLattice.covolume (rowLattice (orthonormalRows frame (b.ofZLatticeBasis ℝ L))) =
      ZLattice.covolume L := by
  rw [covolume_orthonormal_coordinates, b.ofZLatticeBasis_span ℝ]

/-- The determinant factors of an integer lattice and its integral dual
are reciprocal. The actual dual submodule is generated by the dual basis;
its matrix times the transpose of the original row matrix is the identity. -/
theorem covolume_dual_mul (frame : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E) :
    ZLattice.covolume (BilinForm.dualSubmodule (innerₗ E) (Submodule.span ℤ (Set.range b))) *
      ZLattice.covolume (Submodule.span ℤ (Set.range b)) = 1 := by
  let form : LinearMap.BilinForm ℝ E := innerₗ E
  have nondegenerate : form.Nondegenerate := by
    constructor
    · intro x allZero
      exact inner_self_eq_zero.mp (allZero x)
    · intro x allZero
      exact inner_self_eq_zero.mp (allZero x)
  let d := form.dualBasis nondegenerate b
  have dualSpan :
      BilinForm.dualSubmodule (innerₗ E) (Submodule.span ℤ (Set.range b)) =
        Submodule.span ℤ (Set.range d) :=
    BilinForm.dualSubmodule_span_of_basis form nondegenerate b
  have pairing : orthonormalRows frame d * Matrix.transpose (orthonormalRows frame b) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, orthonormalRows_apply, frame.coe_toBasis_repr_apply,
      frame.repr_apply_apply]
    calc
      _ = ∑ k, ⟪d i, frame k⟫_ℝ * ⟪frame k, b j⟫_ℝ := by
        exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (d i) (frame k)]
      _ = ⟪d i, b j⟫_ℝ := frame.sum_inner_mul_inner (d i) (b j)
      _ = _ := by
        change form (d i) (b j) = _
        have coordinates : form (d i) (b j) = if j = i then 1 else 0 :=
          BilinForm.apply_dualBasis_left nondegenerate b i j
        rw [coordinates]
        by_cases same : i = j
        · subst j
          rfl
        · rw [ite_eq_right (Ne.symm same), ite_eq_right same]
  have detPair :
      (orthonormalRows frame d).det * (orthonormalRows frame b).det = 1 := by
    have equality := congrArg Matrix.det pairing
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at equality
  rw [dualSpan, ← covolume_orthonormal_coordinates frame d,
    ← covolume_orthonormal_coordinates frame b,
    covolume_rowLattice _ (orthonormalRows_nonsingular frame d),
    covolume_rowLattice _ (orthonormalRows_nonsingular frame b),
    ← abs_mul, detPair, abs_one]

/-- Reciprocal covolume of the integral dual of a Euclidean ℤ-lattice, with
no analytic estimate. This is the intermediate determinant in the matched peel. -/
theorem covolume_dual (frame : OrthonormalBasis ι ℝ E) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L) :
    ZLattice.covolume (BilinForm.dualSubmodule (innerₗ E) L) = (ZLattice.covolume L)⁻¹ := by
  have product := covolume_dual_mul frame (b.ofZLatticeBasis ℝ L)
  rw [b.ofZLatticeBasis_span ℝ] at product
  calc
    _ = (ZLattice.covolume (BilinForm.dualSubmodule (innerₗ E) L) * ZLattice.covolume L) *
        (ZLattice.covolume L)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ (ZLattice.covolume_ne_zero L volume), mul_one]
    _ = _ := by rw [product, one_mul]

end OrthonormalTransport

end KiwiLean.R189.AdaptedCovolume
