import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Tactic

/-! # Simultaneous affine normal form for a group fixing a true boundary point
The same explicit determinant-one matrix is used for every element of
the family. In particular we are conjugating the whole covering action on
the actual upper half-plane, not merely diagonalizing matrices separately.
-/
namespace KiwiLean.R405
open Matrix Function
open scoped MatrixGroups UpperHalfPlane

private def sendBoundaryToInfinity (r:ℝ) : SL(2,ℝ) :=
  ⟨!![0,-1;1,-r],by simp [Matrix.det_fin_two]⟩

private theorem conjugate_fix_infinity (r:ℝ) (B:SL(2,ℝ))
    (h:B 0 0*r+B 0 1=r*(B 1 0*r+B 1 1)) :
    (sendBoundaryToInfinity r * B * (sendBoundaryToInfinity r)⁻¹) 1 0=0 := by
  let H:=sendBoundaryToInfinity r
  have inv :(↑(H⁻¹):Matrix (Fin 2) (Fin 2) ℝ)=!![-r,1;-1,0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
    simp [H,sendBoundaryToInfinity,Matrix.adjugate_fin_two]
  change ((↑(H*B*H⁻¹):Matrix (Fin 2) (Fin 2) ℝ) 1 0)=0
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,inv]
  simp [H,sendBoundaryToInfinity,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  linear_combination -h

/-- All transformations in the original upper-half-plane family
simultaneously have genuine affine reads with positive slopes. -/
theorem one_conjugacy_affine {ι:Type*} (D:ι→SL(2,ℝ))
    (one:(∀i,D i 1 0=0) ∨ ∃r:ℝ,∀i,D i 0 0*r+D i 0 1=r*(D i 1 0*r+D i 1 1)) :
    ∃ H:SL(2,ℝ),∃ a b:ι→ℝ,(∀i,0<a i) ∧ ∀i (z:UpperHalfPlane),
      ((H • (D i • (H⁻¹ • z)):UpperHalfPlane):ℂ)=(a i:ℂ)*z+b i := by
  classical
  have ex :∃H:SL(2,ℝ),∀i,(H*D i*H⁻¹) 1 0=0 := by
    rcases one with h|⟨r,h⟩
    · exact ⟨1,by simpa using h⟩
    · exact ⟨sendBoundaryToInfinity r,fun i => conjugate_fix_infinity r (D i) (h i)⟩
  obtain ⟨H,h⟩:=ex
  choose a b e using fun i => UpperHalfPlane.exists_SL2_smul_eq_of_apply_zero_one_eq_zero _ (h i)
  refine ⟨H,fun i=>(a i:ℝ),b,fun i=>(a i).2,fun i z => ?_⟩
  have hh:=congrFun (e i) z
  change (H*D i*H⁻¹) • z = b i +ᵥ (a i • z) at hh
  rw [mul_smul,mul_smul] at hh
  rw [hh,UpperHalfPlane.coe_vadd,UpperHalfPlane.coe_pos_real_smul,Complex.real_smul,add_comm]
  
#print axioms one_conjugacy_affine
end KiwiLean.R405
