import KiwiLean.R404.Dec24GPSNolinFourSignature
import KiwiLean.R404.Dec24GPSPublishedFourWindow
/-! Published fixed-word constants (not a uniform extra assumption)
supply all ordinary mixed four-arm estimates in the whole small window. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter Function MeasureTheory Clock
open scoped ENNReal Topology
theorem PrintedNolinFour.comparison {ε:ℝ} (src:PrintedNolinFour ε) : NolinFourComparison ε := by
  obtain ⟨B,hB,free,all⟩:=printed_four_uniform src
  exact ⟨1,B,one_pos,hB,free,fun p _ k h below s=>all p k h below s⟩
theorem pivotal_window_from_printed {D:ℝ→Set Site}{C ε q g η d:ℝ}
    (circles:∀ᶠ R:ℝ in atTop,BoundaryCircle (D R) R C)
    (source:DGLZMixedFour D)(strips:PublishedStrips ε q g η)(nolin:PrintedNolinFour ε)
    (sharp4:Sharp (fun R=>Clock.weight (diskExit R)) d):
    ∃E>0,∃H≥1,Window E H :=
  four_window_from_nolin_dglz circles source strips nolin.comparison sharp4
#print axioms pivotal_window_from_printed
end KiwiLean.R404.Triangular.OrdinaryArms
end
