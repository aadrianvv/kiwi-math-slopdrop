import KiwiLean.R404.Dec23StripCircuitCore
import KiwiLean.R398.Dec23CriticalStripWindows
import KiwiLean.R404.TriangularReservoirCylinderTests

/-! Native critical annuli at every center. The side tests produce an actual surrounding
lattice circuit; translation takes place on the unbiased infinite product law. -/
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical
noncomputable section

theorem critical_record_rings : ∃ q:ℝ,0<q ∧ ∀ z:Site,∀ l:ℕ,20≤l →
    q≤(siteLaw critical).real (SupportedColorTest.annularOpenTest z l).event := by
  obtain ⟨q,qp,W⟩:=record_critical_strip_windows
  refine ⟨(q^41)^4,by positivity,?_⟩
  intro z l hl
  exact (W l).open_circuit (by omega) z hl (j:=20) (by decide) (by omega)

#print axioms critical_record_rings
end
end KiwiLean.R404.Triangular.RecordCross
