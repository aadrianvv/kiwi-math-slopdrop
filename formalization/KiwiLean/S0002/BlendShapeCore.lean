import KiwiLean.S0002.FamilyHessianBase
import KiwiLean.S0002.NegativeTrialFrame
/-! Compactness in all three parameters yields the same ε for every normal
basepoint, tangent direction, and interpolation shape. -/
set_option maxHeartbeats 10000
namespace KiwiLean.S0002.FamilyHessian
open KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Filter Metric NormedSpace
open scoped Topology InnerProductSpace ContDiff
variable (G : ℝ×E→ℝ) (hG : ContDiff ℝ 2 G)
/-- The actual r→f affine interpolation is jointly regular as a function of
the interpolation parameter and the true Euclidean ambient variable. -/
def blend (s : ℝ) (x : E) :=
  (1-s)*Perturbation.rIn (1/2) (xyz x)+s*fEuclidean x

theorem rEuclidean_smooth (k:WithTop ℕ∞) : ContDiff ℝ k (fun x:E=>Perturbation.rIn (1/2) (xyz x)) :=
  NegativeTrial.q_smooth k

theorem blend_smooth : ContDiff ℝ 2 (fun p : ℝ×E ↦ blend p.1 p.2) := by
  have R : ContDiff ℝ 2 (fun p:ℝ×E=>Perturbation.rIn (1/2) (xyz p.2)) := (rEuclidean_smooth 2).comp contDiff_snd
  have F : ContDiff ℝ 2 (fun p:ℝ×E=>fEuclidean p.2) := (fEuclidean_smooth 2).comp contDiff_snd
  unfold blend
  apply ContDiff.add
  · exact (contDiff_const.sub contDiff_fst).mul R
  · exact contDiff_fst.mul F

#print axioms rEuclidean_smooth
#print axioms blend_smooth
end
end KiwiLean.S0002.FamilyHessian
