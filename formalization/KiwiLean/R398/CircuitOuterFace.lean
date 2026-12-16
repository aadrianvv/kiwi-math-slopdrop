import KiwiLean.R398.CircuitPower
import KiwiLean.R404.TriangularOuterFaceBridge

/-! The shared planar input can be supplied as the ordinary
biconnected-plane-graph outer-face theorem. That graph theorem is
not itself taken as an axiom or asserted without a proof. -/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular

theorem annularExteriorGeometry_of_outerFace (h : SimpleOuterFaceBoundary) :
    AnnularExteriorGeometry :=
  fun _ _ => AnnularCandidate.exteriorEnvelope_of_simpleOuterFaceBoundary h

theorem commonCircuitPower_of_outerFace {p c γ : ℝ} (rs : AttachmentRSW p)
    (search : AnnularSearchRSW c) (h : SimpleOuterFaceBoundary) (γ0 : 0 < γ) (γ1 : γ < 1) :
    ∃ β : ℝ, 0 < β ∧ CommonCircuitPower γ β :=
  commonCircuitPower_of_annularRSW rs search (annularExteriorGeometry_of_outerFace h) γ0 γ1

end KiwiLean.R398.Arm
