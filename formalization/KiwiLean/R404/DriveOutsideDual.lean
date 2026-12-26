import KiwiLean.R404.DriveOutsideOpposite

/-! A dual compression bound without lower inclusions of solid arcs
in random ports. Each colour needs only an upper cover of exterior
contacts, and the two covering pairs need to alternate. -/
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

structure Bounds (U L A B J K : Set Site) : Prop where
  off : Disjoint A U
  far : Disjoint B U
  stop : ¬ across L A B
  front : port L U A ⊆ J
  back : port L U B ⊆ K

theorem Bounds.enclose (h : Bounds U L A B J K) :
    passage L U A B b ⊆ test U J K b ∪ obstruction L U J K b :=
  upper_or_failed h.off h.far h.stop h.front h.back

theorem paired {D : Pointed U} {z : Triple}
    (both : ∀ ω, ω ∈ passage L U A B b ∨ ω ∈ passage L' U A' B' (!b))
    (p : Bounds U L A B J K) (q : Bounds U L' A' B' J' K')
    (ord : Ordered D z J K J' K') :
    Exact.mass (errors (passage L U A B b) (test U J K b)) ≤
      Exact.mass (obstruction L U J K b) + Exact.mass (obstruction L' U J' K' (!b)) := by
  refine (measureReal_mono ?_).trans (measureReal_union_le ..)
  rintro ω (⟨a,no⟩|⟨a,no⟩)
  · exact Or.inl (p.enclose a |>.resolve_left no)
  exact Or.inr ((q.enclose ((both ω).resolve_left no)).resolve_left (ord.exclude a))

theorem dual {D : Pointed U} {z : Triple} (E : Pointed V)
    {p q r s : ℝ} (pq : p ≤ q) (qr : q ≤ r) (rs : r ≤ s) (sp : s ≤ p+2*π)
    (sub : U ⊆ V) (b : Bool)
    (white : Bounds U (exterior V U ν b) (side E p q) (side E r s) J K)
    (black : Bounds U (exterior V U ν (!b)) (side E q r) (side E s (p+2*π)) J' K')
    (ord : Ordered D z J K J' K') :
    Exact.mass (errors (passage (exterior V U ν b) U (side E p q) (side E r s) b)
        (test U J K b)) ≤
      Exact.mass (obstruction (exterior V U ν b) U J K b) +
      Exact.mass (obstruction (exterior V U ν (!b)) U J' K' (!b)) :=
  paired (fun _ => either E pq qr rs sp sub) white black ord

#print axioms dual

end Outside

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
