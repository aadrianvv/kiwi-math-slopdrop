import KiwiLean.R404.DriveOutsideContacts
import KiwiLean.R404.DriveCellReverse

/-! Marking opposite pairs of banks in a genuine disk chart. Covering
uses closed side arcs. Exclusion needs only one pair of banks to
have exposed midpoints strictly between the marks. -/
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

namespace Outside
variable {U V A B L S J K : Set Site}

open KiwiLean.R404.GPSRoom KiwiLean.R404.GPSRoom.Signals

open PivotalAngle Boundary KS.Hex
variable {J' K' A' B' L' : Set Site}

def side (E : Pointed U) (l r : ℝ) :=
  {x ∈ U | ∃ t ∈ Icc l r, E.edge t ∈ KiwiLean.R398.Arm.tile x}

structure Ordered (E : Pointed U) (z : Triple) (J K J' K' : Set Site) : Prop where
  start : ∀ x ∈ J ∩ U, ∃ i, Exposed U x i ∧ E.offset (middle x i) < z 0
  stop : ∀ y ∈ K ∩ U, ∃ j, Exposed U y j ∧ E.offset (middle y j) ∈ Ioo (z 1) (z 2)
  left : J' ⊆ side E (z 0) (z 1)
  right : K' ⊆ side E (z 2) (2*π)

theorem side_iff {E : Pointed U} {p q r s : ℝ} (sub : S ⊆ U) :
    across S (side E p q) (side E r s) ↔ straddles E S p q r s :=
  ⟨by rintro ⟨x,a,y,b,w⟩;exact ⟨x,y,w,a.2,b.2⟩,
    by rintro ⟨x,y,w,a,b⟩;exact ⟨x,⟨sub w.1,a⟩,y,⟨sub w.target_mem,b⟩,w⟩⟩

theorem Ordered.exclude {E : Pointed U} {z : Triple} (ord : Ordered E z J K J' K')
    (p : across (U ∩ bit ω b) J K) (q : across (U ∩ bit ω (!b)) J' K') : False := by
  obtain ⟨x,a,y,d,w⟩ := p
  obtain ⟨i,s,l⟩ := ord.start x ⟨a,w.1.1⟩
  obtain ⟨j,t,r⟩ := ord.stop y ⟨d,w.target_mem.1⟩
  obtain ⟨u,h,v,k,path⟩ := q
  exact opposed (D:=E) (z:=z) inter_subset_left inter_subset_left
    (RimDuality.apart ω b).symm s t l r w ⟨u,v,path,(ord.left h).2,(ord.right k).2⟩

#print axioms Ordered.exclude

end Outside

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
