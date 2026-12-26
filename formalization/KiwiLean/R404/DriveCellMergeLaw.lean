import KiwiLean.R404.DriveCellMerge
import KiwiLean.R404.DriveCellVisible
import KiwiLean.R404.DriveCellLaw

/-! Exact consistency of the one-cell law under block assembly.
Every multiplication of lattice side lengths corresponds to a product
of copies followed by the same measurable operation on their boundaries. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {G : Records} {a : Sheets}

open Relation
variable {V : Set Site}

set_option synthInstance.maxSize 512 in
theorem merge_measurable (m n : ℕ) : Measurable (merge m n) := by
  refine Measurable.of_eval fun b => Measurable.of_eval fun x => Measurable.of_eval fun y => ?_
  let f := fun G => merge m n G b x y
  have yes : MeasurableSet (f ⁻¹' {true}) := by
    apply IsOpen.measurableSet
    apply isOpen_iff_mem_nhds.mpr
    intro G h
    simp only [f,merge,mem_preimage,mem_singleton_iff,decide_eq_true_eq] at h
    obtain ⟨hx,hy,r⟩ := h
    filter_upwards [r.nearby] with H hr
    simp only [f,merge,mem_preimage,mem_singleton_iff,decide_eq_true_eq]
    exact ⟨hx,hy,hr⟩
  have eq : f = (f ⁻¹' {true}).piecewise (fun _ => true) (fun _ => false) := by
    funext G
    cases h : f G <;> simp [h]
  change Measurable f
  rw [eq]
  exact Measurable.piecewise yes measurable_const measurable_const

theorem merge_preserving (m : ℕ) (p : 0 < n) :
    MeasurePreserving (merge m n) (product n) (law (m*n)) := by
  have meas := merge_measurable m n
  have eq : merge m n ∘ tables n = record (m*n) ∘ sample n := funext (merge_exact m p)
  have mp : MeasurePreserving (sample n) independent crit := assemble_preserving _ _
  refine ⟨meas,?_⟩
  rw [← (tables_preserving n).map_eq,Measure.map_map meas (tables_preserving n).measurable,
    eq,← Measure.map_map (record_measurable _) mp.measurable,mp.map_eq]
  rfl

#print axioms merge_preserving

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
