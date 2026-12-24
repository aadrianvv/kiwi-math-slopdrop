import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A coordinate version of Minkowski's convex body theorem and the
reciprocal determinant calculation for a dual basis. -/
namespace KiwiLean.P9a.Geometry
open Set Module Submodule MeasureTheory
open scoped Matrix
noncomputable section

variable {n : ℕ}

/-- A short nonzero lattice vector in a sup norm box. -/
theorem short_box [NeZero n] (b : Basis (Fin n) ℝ (Fin n → ℝ)) {r : ℝ} (hr : 0 < r)
    (hd : |(Matrix.of b).det| ≤ r ^ n) :
    ∃ x ∈ span ℤ (range b), x ≠ 0 ∧ ∀ i, |x i| ≤ r := by
  let S := Icc (fun _ : Fin n ↦ -r) (fun _ ↦ r)
  have hc : Convex ℝ S := convex_Icc _ _
  have hs : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    exact ⟨fun i ↦ neg_le_neg (hx.2 i), fun i ↦ neg_le.mp (hx.1 i)⟩
  have hm : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (Fin n → ℝ) ≤ volume S := by
    rw [ZSpan.volume_fundamentalDomain, finrank_pi, Fintype.card_fin]
    have hv : volume S = ENNReal.ofReal (r ^ n) * 2 ^ n := by
      rw [show S = Icc (fun _ : Fin n ↦ -r) (fun _ ↦ r) from rfl, Real.volume_Icc_pi]
      simp only [sub_neg_eq_add, ← mul_two, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ENNReal.ofReal_mul hr.le, ENNReal.ofReal_ofNat, mul_pow,
        ENNReal.ofReal_pow hr.le]
    rw [hv]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hd) _
  let L := (span ℤ (range b)).toAddSubgroup
  have : Countable L := inferInstanceAs (Countable (span ℤ (range b)))
  obtain ⟨x, hx, h⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs hc isCompact_Icc hm
  exact ⟨x.val, x.property, fun h ↦ hx (Subtype.ext h), fun i ↦ abs_le.mpr ⟨h.1 i, h.2 i⟩⟩

/-- Dual basis as rows of the inverse transpose. -/
theorem reciprocal_basis (b : Basis (Fin n) ℝ (Fin n → ℝ)) :
    ∃ c : Basis (Fin n) ℝ (Fin n → ℝ), |(Matrix.of c).det| = |(Matrix.of b).det|⁻¹ ∧
      ∀ i j, b i ⬝ᵥ c j = if i = j then 1 else 0 := by
  let M := Matrix.of b
  let N := M⁻¹ᵀ
  have hu : IsUnit M.det := by
    rw [show M = Matrix.of b from rfl, ← Pi.basisFun_det_apply]
    exact (Pi.basisFun ℝ _).isUnit_det b
  have hd : N.det = M.det⁻¹ := by
    rw [show N = M⁻¹ᵀ from rfl, Matrix.det_transpose, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
  have hi := Matrix.linearIndependent_rows_of_det_ne_zero
    (show N.det ≠ 0 by rw [hd]; exact inv_ne_zero hu.ne_zero)
  let c := basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ N i) hi
    (Module.finrank_pi ℝ).symm
  have hc : ⇑c = fun i ↦ N i := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  refine ⟨c, ?_, ?_⟩
  · rw [hc]
    change |N.det| = |M.det|⁻¹
    rw [hd, abs_inv]
  intro i j
  rw [hc]
  change (M * M⁻¹) i j = _
  rw [Matrix.mul_nonsing_inv M hu, Matrix.one_apply]

#print axioms short_box
#print axioms reciprocal_basis
end
end KiwiLean.P9a.Geometry
