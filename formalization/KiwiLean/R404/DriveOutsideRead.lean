import KiwiLean.R404.DriveOutsideBracket
import KiwiLean.R404.DriveOutsideLeak
import KiwiLean.R404.DriveExchangeStep

/-! Quantitative cost of reducing a wired read to one cell contact.
All discrepancies are charged to the inner aperture enlargement
and simultaneous escapes from both terminal clusters. -/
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

def passage (L U A B : Set Site) (b : Bool) : Set Config :=
  {ω | across (L ∪ (U ∩ bit ω b)) A B}

def test (U J K : Set Site) (b : Bool) : Set Config :=
  {ω | across (U ∩ bit ω b) J K}

def obstruction (L U J K : Set Site) (b : Bool) : Set Config :=
  {ω | let S := U ∩ bit ω b
       leak L U S J ∧ leak L U S K ∧ ¬ Bypass L U S J K}

theorem swap {X : Set Site} (w : across X A B) : across X B A := by
  obtain ⟨x,a,y,b,p⟩ := w
  exact ⟨y,b,x,a,walk_reverse p⟩

theorem upper_or_failed (off : Disjoint A U) (far : Disjoint B U)
    (stop : ¬ across L A B) (front : port L U A ⊆ J) (back : port L U B ⊆ K) :
    passage L U A B b ⊆ test U J K b ∪ obstruction L U J K b := by
  intro ω h
  by_cases seen : ω ∈ test U J K b
  · exact Or.inl seen
  have a : Disjoint A (U ∩ bit ω b) := off.mono_right inter_subset_left
  have q : Disjoint B (U ∩ bit ω b) := far.mono_right inter_subset_left
  exact Or.inr ⟨(upper_or_leak inter_subset_left a q stop front back h).resolve_left seen,
    (upper_or_leak inter_subset_left q a (fun j => stop (swap j)) back front
      (swap h)).resolve_left (fun j => seen (swap j)),
    fun ok => seen (upper inter_subset_left a q stop front back ok h)⟩

theorem estimate {I R : Set Site} (off : Disjoint A U) (far : Disjoint B U)
    (stop : ¬ across L A B) (front : port L U A ⊆ J) (back : port L U B ⊆ K)
    (small : I ⊆ port L U A) (short : R ⊆ port L U B) :
    Exact.mass (errors (passage L U A B b) (test U I R b)) ≤
      Exact.mass (test U J K b \ test U I R b) + Exact.mass (obstruction L U J K b) := by
  have lo : test U I R b ⊆ passage L U A B b :=
    fun _ h => lower small short h
  have hi := upper_or_failed (b:=b) off far stop front back
  have sub : errors (passage L U A B b) (test U I R b) ⊆
      (test U J K b \ test U I R b) ∪ obstruction L U J K b := by
    unfold errors
    tauto_set
  exact (measureReal_mono sub).trans (measureReal_union_le ..)

#print axioms estimate

end Outside

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
