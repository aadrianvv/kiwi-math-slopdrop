import KiwiLean.R033.GridResponseBounds
import KiwiLean.R033.GridDirichletExists
import KiwiLean.R033.SechGridDet

/-! The exact finite determinant reduces to the killed symmetric walk,
up to an explicit boundary factor of polynomial size. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem sech_grid_compare (G : PathLaw stationary) (n : ℕ) (h : ℝ)
    (ne : Even n) (hp : 0 < h) :
    ∃ b : ℝ, 1 ≤ b ∧ b ≤ 4*((n : ℝ)+2)^4 ∧
      16*((n : ℝ)+1)*sechGridPrice G (n+2) h ^ 2 = b * (1-jumpMatrix n h).det := by
  obtain ⟨v,a,f,l⟩ := gridHarmonic_exists n hp
  obtain ⟨lo,hi⟩ := gridResponse_bound hp a f l
  refine ⟨_,lo,hi,?_⟩
  rw [←gridSystem_schur a f l,gridSystem_det,signGridMatrix,
    ←sech_grid_det G (n+2) h (ne.add (by decide)) hp,pow_add,div_pow,one_pow]
  field_simp
  ring

#print axioms sech_grid_compare
end KiwiLean.R033
