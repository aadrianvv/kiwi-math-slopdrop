import KiwiLean.R404.Dec23FixedGPSAreaCells
import KiwiLean.R404.Dec23FixedSignedDataset
import KiwiLean.R404.Dec24GPSPlanarChart

/-! Literal name for the two fixed physical windows of a signed stencil. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross.SignedAreaStencil
def recordedCell (S : SignedAreaStencil) (k : S.V × Bool) : Set (ℝ × ℝ) :=
  planarAxial ⁻¹' fixedGpsTile (if k.2 then S.rootScale else S.outerScale) S.spacing k.1

end KiwiLean.R404.Triangular.RecordCross.SignedAreaStencil
end
