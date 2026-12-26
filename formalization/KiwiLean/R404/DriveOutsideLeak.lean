import KiwiLean.R404.DriveOutsideTrip

/-! A sharper test for when one contact misses a passage. The first
exterior excursion leaving the inner cluster fed by the first bank
must have two distinct, nonadjacent inner endpoints. -/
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

def fed (S J : Set Site) := {x | ∃ a ∈ J, Walk S a x}

def leak (L U S J : Set Site) :=
  ∃ x ∈ fed S J, ∃ y ∈ S, y ∉ fed S J ∧ neutral L U x y ∧ x ≠ y ∧ ¬ adjacent x y

theorem Trip.connected (h : Trip L U S A x) (front : port L U A ⊆ J)
    (closed : ¬ leak L U S J) : x ∈ fed S J := by
  induction h with
  | start p w => exact ⟨_,front p,w⟩
  | @hop x y z prev e w ih =>
    have hit : y ∈ fed S J := by
      by_contra miss
      refine closed ⟨x,ih,y,w.1,miss,e,fun eq => miss (eq ▸ ih),?_⟩
      intro adj
      obtain ⟨a,u,p⟩ := ih
      exact miss ⟨a,u,p.tail adj w.1⟩
    obtain ⟨a,u,p⟩ := hit
    exact ⟨a,u,p.trans w⟩

theorem upper_or_leak (sub : S ⊆ U) (off : Disjoint A S) (far : Disjoint B S)
    (stop : ¬ across L A B) (front : port L U A ⊆ J) (back : port L U B ⊆ K)
    (w : across (L ∪ S) A B) : across S J K ∨ leak L U S J := by
  obtain ⟨z,i,h⟩ := ((alternating sub off far).mp w).resolve_left stop
  refine or_iff_not_imp_right.mpr fun no => ?_
  obtain ⟨a,u,p⟩ := h.connected front no
  exact ⟨a,u,z,back i,p⟩

theorem two_ports (sub : S ⊆ U) (off : Disjoint A S) (far : Disjoint B S)
    (stop : ¬ across L A B) (w : across (L ∪ S) A B) :
    (port L U A ∩ S).Nonempty ∧ (port L U B ∩ S).Nonempty := by
  obtain ⟨z,i,h⟩ := ((alternating sub off far).mp w).resolve_left stop
  refine ⟨?_,z,i,h.last⟩
  clear i
  induction h with
  | start p w => exact ⟨_,p,w.1⟩
  | hop _ _ _ ih => exact ih

#print axioms upper_or_leak

end Outside

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
