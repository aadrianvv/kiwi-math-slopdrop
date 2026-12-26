import KiwiLean.R404.DriveOutsideTrip

/-! Compress a boundary wiring to a single contact. Short excursions
may be duplicated inside the cell. An excursion into the first
terminal allows a restart and one from the last terminal finishes. -/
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

def Bypass (L U S J K : Set Site) := ∀ ⦃x y⦄, neutral L U x y → x ∈ S → y ∈ S →
  y ∈ J ∨ x ∈ K ∨ Walk S x y

theorem Trip.finish (h : Trip L U S A x) (front : port L U A ⊆ J)
    (bypass : Bypass L U S J K) :
    across S J K ∨ ∃ a ∈ J, Walk S a x := by
  induction h with
  | start p w => exact Or.inr ⟨_,front p,w⟩
  | @hop x y z prev e w ih =>
    rcases ih with ok|⟨a,u,p⟩
    · exact Or.inl ok
    rcases bypass e prev.last w.1 with h|h|q
    · exact Or.inr ⟨y,h,w⟩
    · exact Or.inl ⟨a,u,x,h,p⟩
    exact Or.inr ⟨a,u,(p.trans q).trans w⟩

theorem upper (sub : S ⊆ U) (off : Disjoint A S) (far : Disjoint B S)
    (stop : ¬ across L A B) (front : port L U A ⊆ J) (back : port L U B ⊆ K)
    (bypass : Bypass L U S J K) (w : across (L ∪ S) A B) : across S J K := by
  obtain ⟨z,i,h⟩ := ((alternating sub off far).mp w).resolve_left stop
  rcases h.finish front bypass with ok|⟨a,u,p⟩
  · exact ok
  exact ⟨a,u,z,back i,p⟩

theorem lower (front : J ⊆ port L U A) (back : K ⊆ port L U B)
    (w : across S J K) : across (L ∪ S) A B := by
  obtain ⟨a,p,b,q,w⟩ := w
  exact direct (U:=U) ⟨a,front p,b,back q,w⟩

theorem one_contact (sub : S ⊆ U) (off : Disjoint A S) (far : Disjoint B S)
    (stop : ¬ across L A B) (bypass : Bypass L U S (port L U A) (port L U B)) :
    across (L ∪ S) A B ↔ across S (port L U A) (port L U B) :=
  ⟨upper sub off far stop Subset.rfl Subset.rfl bypass,direct⟩

#print axioms one_contact

end Outside

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
