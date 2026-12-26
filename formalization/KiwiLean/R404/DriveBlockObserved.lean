import KiwiLean.R404.DriveBlockToggle

/-! An observed block is one in which at least one sign was examined.
Flipping an unobserved block preserves the full list of examined
sites, even when observations are made adaptively. -/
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

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


def queried (W : Site → Set Config) (U : Set Site) := ⋃ i ∈ U, W i

theorem member : ω ∈ queried W U ↔ ∃ i ∈ U, ω ∈ W i := by
  simp [queried]

theorem involute (U : Set Site) (ω : Config) : invert U (invert U ω) = ω := by
  funext i
  by_cases q : i ∈ U <;> simp [invert,q]

variable (h : Search A W)
include h

theorem observed (U : Set Site) : MeasurableSet (queried W U) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => h.seen i

theorem unseen (fin : U.Finite) (no : ω ∉ queried W U) :
    (invert U ω ∈ A ↔ ω ∈ A) ∧ ∀ i, invert U ω ∈ W i ↔ ω ∈ W i := by
  induction U, fin using Set.Finite.induction_on with
  | empty => simp [show invert ∅ ω = ω by funext i;simp [invert]]
  | @insert x U out _ ih =>
    have eq : invert (insert x U) ω = turn x (invert U ω) := by
      funext i
      by_cases e : i = x
      · simp [turn,invert,e,out]
      simp [turn,invert,e]
    rw [eq]
    obtain ⟨p,q⟩ := ih (fun m => no (member.mpr (by
      obtain ⟨i,u,v⟩ := member.mp m
      exact ⟨i,mem_insert_of_mem _ u,v⟩)))
    have m : invert U ω ∉ W x := fun a => no (member.mpr ⟨x,mem_insert ..,(q x).mp a⟩)
    obtain ⟨a,b⟩ := h.stable _ _ m
    exact ⟨a.trans p,fun i => (b i).trans (q i)⟩

theorem concealed (fin : U.Finite) (no : ω ∉ queried W U) (V : Set Site) :
    invert U ω ∈ queried W V ↔ ω ∈ queried W V := by
  simp only [member,(unseen h fin no).2]

theorem fixed (fin : U.Finite) (ω : Config) : invert U ω ∈ queried W U ↔ ω ∈ queried W U := by
  constructor
  · exact fun a => Classical.byContradiction fun no => no ((concealed h fin no U).mp a)
  intro a
  by_contra no
  have b := concealed h fin no U
  rw [involute] at b
  exact no (b.mp a)

#print axioms fixed

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
