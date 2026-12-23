import KiwiLean.S0002.EqualityOctahedral
import KiwiLean.S0002.EuclideanPerturbation
import KiwiLean.S0002.PathSpeedContinuity
import KiwiLean.S0002.NegativeTrialFrame
import Mathlib.Data.Fin.VecNotation

/-! Lift the coordinate exclusion to the actual Euclidean radial sphere.
A putative arbitrary quadratic equation is ruled out without an input
symmetry assumption on that quadratic form. -/
namespace KiwiLean.S0002.PhysicalFourier
open Real EqualityCompanion GirthContinuity NegativeTrial
open _root_.KiwiLean.S0002.Pullback
open scoped InnerProductSpace
noncomputable section

def interpolant (s : ℝ) : E→ℝ := GirthContinuity.blend q fEuclidean s

theorem interpolant_coordinates (s x y z : ℝ) : interpolant s (xyz.symm ![x,y,z])=fullPath s x y z := by
  unfold interpolant GirthContinuity.blend q NegativeRDirection.quartic fEuclidean fullPath
  rw [xyz.apply_symm_apply]

private theorem xyz_unit (x y z : ℝ) (hu : x^2+y^2+z^2=1) : ‖xyz.symm ![x,y,z]‖=1 := by
  let w := xyz.symm ![x,y,z]
  have W : xyz w= ![x,y,z] := xyz.apply_symm_apply _
  have H : ‖w‖^2=x^2+y^2+z^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have c0 : w 0=x := congrFun W 0
    have c1 : w 1=y := congrFun W 1
    have c2 : w 2=z := congrFun W 2
    simp [Fin.sum_univ_succ,c0,c1,c2,add_assoc]
  nlinarith only [H,hu,norm_nonneg w]

/-- Literal ambient radial family is not the boundary of ANY origin-centred
quadratic ellipsoid, hence not linearly Euclidean. -/
theorem interpolant_not_quadratic (s ε : ℝ) (hε : ε≠0) :
  ¬∃ a b c d e f : ℝ,∀ u : E,‖u‖=1→
    quadratic a b c d e f (xyz (radial (interpolant s) ε u) 0)
      (xyz (radial (interpolant s) ε u) 1) (xyz (radial (interpolant s) ε u) 2)=1 := by
  rintro ⟨a,b,c,d,e,f,H⟩
  apply actual_no_ellipsoid s ε a b c d e f hε
  intro x y z hu
  have h := H (xyz.symm ![x,y,z]) (xyz_unit x y z hu)
  unfold radial at h
  rw [map_smul,interpolant_coordinates,xyz.apply_symm_apply] at h
  simpa using h

#print axioms interpolant_not_quadratic
end
end KiwiLean.S0002.PhysicalFourier
