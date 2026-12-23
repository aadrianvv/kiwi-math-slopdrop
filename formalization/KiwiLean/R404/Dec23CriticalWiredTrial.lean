import KiwiLean.R404.Dec23RecordRings
import KiwiLean.R398.WiredAttachment

/-! The exact 9s-to-20s annular circuit in the critical bootstrap is furnished by
a translated literal surrounding-circuit trial. This is the wired event itself,
not an unspecified RSW comparison principle. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Classical

theorem critical_wired_annular_circuits :
    ∃ q:ℝ,0<q ∧ ∀s:ℕ,2≤s → q≤(siteLaw critical).real (openCircuit (9*s) (20*s)) := by
  obtain ⟨q,qp,H⟩:=critical_record_rings
  refine ⟨q,qp,?_⟩
  intro s hs
  refine (H 0 (20*s) (by omega)).trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ω ⟨C,h⟩
  refine ⟨C.val,C.property.1,?_⟩
  intro x hx
  have B:=C.boundary_lower hx
  exact ⟨by omega,C.boundary_subset_box hx,h x hx⟩

#print axioms critical_wired_annular_circuits
end KiwiLean.R404.Triangular.RecordCross
end
