import KiwiLean.R398.ArmDomain
import KiwiLean.R404.Dec23EuclideanNoArm
import KiwiLean.R404.Dec23CamiaProbeFunctions

/-! The actual clipped lattice size and its scalar soft tail, independent of all continuum laws. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

def clippedSiteVolume (R K:ℝ) (ω:Config):ℝ:=truncatedVolume (euclideanCutoffBoxScale K*R) ω/R^volumeExponent

theorem clippedSiteVolume_measurable (R K:ℝ):Measurable (clippedSiteVolume R K):=
  (measurable_truncatedVolume _).div_const _

def clippedProbe (K:ℝ) (h:ℕ) (R:ℝ):ℝ:=
  R^armExponent*(∫ω,tailProbe h (clippedSiteVolume R K ω) ∂siteLaw critical)

end KiwiLean.R404.Triangular.RecordCross
end
