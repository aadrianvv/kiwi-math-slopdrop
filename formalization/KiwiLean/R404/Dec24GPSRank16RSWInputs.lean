import KiwiLean.R398.CircuitIteration
import KiwiLean.R398.Dec24ElementaryAnnularSearch
import KiwiLean.R398.Dec23CriticalStripWindows
import KiwiLean.R398.OuterFaceCycle
import KiwiLean.R404.TriangularOuterFaceBridge

/-! All critical RSW and enclosure parameters for the area proof from
the native, unconditional triangular strip bound and the finite graph
outer-face theorem, without the unrelated transform or diameter
asymptotics found in the complete rank-16 package. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set MeasureTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal

theorem actual_area_rsw : ∃ p : ℝ, StripRSW p := by
  obtain ⟨p,hp,H⟩:=record_full_strip_bound
  refine ⟨p,hp,?_⟩
  intro n hn
  have E : strip n=axisRectangle 0 0 (803*n) n := by
    ext z
    simp only [strip,axisRectangle,mem_ofPred_eq,mem_prod,mem_Icc,zero_add,and_assoc]
  have F : stripCross n=horizontalRect 0 0 (803*n) n := by simp [stripCross,horizontalRect,E]
  rw [F]
  exact H n hn

theorem actual_area_exterior : AnnularExteriorGeometry :=
  fun _ _=>AnnularCandidate.exteriorEnvelope_of_simpleOuterFaceBoundary simpleOuterFaceBoundary

#print axioms actual_area_rsw
#print axioms actual_area_exterior
end KiwiLean.R404.GPSOccupation
end
