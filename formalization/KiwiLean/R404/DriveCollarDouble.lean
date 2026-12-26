import KiwiLean.R404.DriveCollarObservation
import KiwiLean.R404.DriveCollarDelete

/-! Intersecting the two retained components gives a single region on
which arbitrary recoloring preserves all signed crossing observations,
including queries with either terminal in the explored domain. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

namespace Collar

variable {x y : Site}

open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)

variable {P Q U : Set Site}


open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {ι : Type} {n : ℕ} {T : Query}

def guard (U : Set Site) (ω : Config) := core U ω ∩ core U (flipColors ω)

theorem erase (d : Domain U) (loc : U ⊆ V ∨ Disjoint U V)
    (off : Disjoint U P ∨ Disjoint U Q) (same : ∀ x ∉ core U ω, ω x = ν x) :
    Collar.link V P Q ω ↔ Collar.link V P Q ν := by
  have eq : core U ω = core U ν := by
    rw [← full d,← full d]
    exact region_stable Subset.rfl fun _ _ h => same _ (by rwa [← full d])
  rw [delete_open d loc off,delete_open d loc off (ω:=ν),← eq]
  exact link_local fun _ m => same _ m.2

theorem shield (d : Domain U) (loc : U ⊆ V ∨ Disjoint U V)
    (off : Disjoint U P ∨ Disjoint U Q) (same : ∀ x ∉ guard U ω, ω x = ν x) (b : Bool) :
    answer V P Q b ω ↔ answer V P Q b ν := by
  unfold answer
  split
  · exact erase d loc off fun _ h => same _ fun m => h m.1
  exact not_congr (erase d loc off fun _ h => congrArg Bool.not (same _ fun m => h m.2))

def Apart (U : Set Site) (F : ι → Query) (n : ℕ) :=
  ∀ i, Disjoint U (stretch (F i).P n).sites ∨ Disjoint U (stretch (F i).Q n).sites

theorem all_votes (d : Domain U) {F : ι → Query} (loc : Fits U F n) (off : Apart U F n)
    (same : ∀ x ∉ guard U ω, ω x = ν x) (i : ι) :
    ω ∈ (F i).vote n ↔ ν ∈ (F i).vote n := by
  rw [vote_iff,vote_iff]
  exact shield d (loc i) (off i) same _

#print axioms all_votes

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
