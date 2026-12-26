import KiwiLean.R404.DriveReadTelescope
import KiwiLean.R404.DriveReadEdge

/-! Averaged seam stability for any positions of the seams, changing
with the lattice spacing. The estimate applies directly to the
arithmetic means appearing in the ranked input. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

theorem line (T : Query) {U : ℕ → Set Site} (thin : ∀ n, Thin (U n)) :
    Mean (fun n => loss (T.vote n) (U n)) 0 := by
  refine telescope (g:=price T) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
    (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) ?_
  intro ε p
  obtain ⟨K,ok⟩ := edge T p
  refine ⟨K,?_⟩
  intro C cp
  filter_upwards [ok C cp] with n pay
  exact pay _ (thin n)

theorem column {j : ℤ} (h : ∀ x ∈ U, x.1 = j) : Thin U := by
  intro x hx y hy e
  change x.1-x.2 = y.1-y.2 at e
  have a := h x hx
  have b := h y hy
  exact Prod.ext (a.trans b.symm) (by omega)

theorem row {j : ℤ} (h : ∀ x ∈ U, x.2 = j) : Thin U := by
  intro x hx y hy e
  change x.1-x.2 = y.1-y.2 at e
  have a := h x hx
  have b := h y hy
  exact Prod.ext (by omega) (a.trans b.symm)

#print axioms line

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
