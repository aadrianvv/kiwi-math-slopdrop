import KiwiLean.R404.Dec23RecordRings
import KiwiLean.R404.Dec23ReflectedCircuits
/-! The two actual monochromatic surrounding-circuit events, including the
closed seal at precisely the same band. No independence of these two events
at the same location is asserted. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical
theorem critical_two_color_annuli :
    ∃q:ℝ,0<q ∧ ∀ z:Site,∀n:ℕ,20≤n →
      q≤(siteLaw critical).real (openSurroundingCircuit z n) ∧
      q≤(siteLaw critical).real (closedShortcutCircuit z n) := by
  obtain ⟨q,qp,H⟩:=critical_record_rings
  refine ⟨q,qp,?_⟩
  intro z n hn
  have E:unitInterval.symm critical=critical:=by apply Subtype.ext;change 1-(1/2:ℝ)=1/2;norm_num
  have red:q≤(siteLaw critical).real (openSurroundingCircuit z n):=H z n hn
  exact ⟨red,by rwa [measureReal_closedCircuit,E]⟩
#print axioms critical_two_color_annuli
end KiwiLean.R404.Triangular.RecordCross
end
