import KiwiLean.R404.DriveCellVisible
import KiwiLean.R404.DriveCellCollapse
import KiwiLean.R404.DriveCellLaw

/-! Exact finite-mesh identity for every panel of the average-price
condition, for all domain overlaps and both signs. The product law
uses only one rhombus's boundary relation as its marginal. -/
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

theorem match_crossing (p : 0 < n) (left : Exact.Segment P) (right : Exact.Segment Q) :
    tables n a ∈ crossing n D P Q b ↔
      sample n a ∈ openPath (stretch D) (stretch P) (stretch Q) b n := by
  constructor
  · rintro ⟨x,hx,y,hy,w⟩
    exact ⟨x,hx,y,hy,expand p w⟩
  rintro ⟨x,hx,y,hy,w⟩
  exact ⟨x,hx,y,hy,collapse p (marked left hx) (marked right hy) w⟩

theorem match_vote (p : 0 < n) (T : Query) :
    tables n a ∈ vote n T ↔ sample n a ∈ T.vote n := by
  have eq := match_crossing (a:=a) (D:=T.D) (b:=T.color) p T.geometry.src T.geometry.dst
  simp only [vote,Query.vote,event,signed]
  split
  · exact eq
  exact not_congr eq

theorem match_panel (p : 0 < n) (F : ι → Query) :
    tables n ⁻¹' panel n F = sample n ⁻¹' Query.panel F n := by
  ext a
  simp only [mem_preimage,panel,mem_iInter,Query.panel,mem_ofPred_eq,match_vote p]

theorem price [Fintype ι] (p : 0 < n) (F : ι → Query) :
    (product n).real (panel n F) = Exact.mass (Query.panel F n) := by
  have mp : MeasurePreserving (sample n) independent crit := assemble_preserving _ _
  rw [← (tables_preserving n).measureReal_preimage (panel_measurable n F).nullMeasurableSet,
    match_panel p,mp.measureReal_preimage (Query.panel_ms F n).nullMeasurableSet]
  rfl

#print axioms price

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
