import KiwiLean.R404.DriveCellPrice
import KiwiLean.R404.DriveCellMean

/-! Equivalent input for the full average-price criterion. Only the
distribution of the boundary relation of one odd-sided rhombus enters
the formula, with independent copies at the integer addresses. -/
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

def BoundaryAverages :=
  ∀ {ι : Type} [Fintype ι] (F : ι → Query), Query.Free F →
    ∃ v, Mean (fun k => (product (odd k)).real (panel (odd k) F)) v

theorem boundary_iff : BoundaryAverages ↔ AveragePrices := by
  have eq {ι : Type} [Fintype ι] (F : ι → Query) (k) :
      (product (odd k)).real (panel (odd k) F) = Exact.mass (Query.panel F (odd k)) :=
    price (by unfold odd;omega) _
  rw [← odd_iff]
  constructor
  · intro h ι _ F free
    simpa only [eq F] using h F free
  intro h ι _ F free
  simp only [eq F]
  exact h F free

#print axioms boundary_iff

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
