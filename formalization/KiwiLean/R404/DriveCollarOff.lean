import KiwiLean.R404.DriveCollarObservation
import KiwiLean.R404.DriveCollarDelete

/-! A single deletion across a mixed panel. Boards may overlap.
Open queries permit one terminal in the explored domain. Queries
excluding closed paths require both terminals outside it. -/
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

def Unmarked (U : Set Site) (F : ι → Query) (n : ℕ) :=
  ∀ i, let p := Disjoint U (stretch (F i).P n).sites
       let q := Disjoint U (stretch (F i).Q n).sites
       if (F i).color then p ∨ q else p ∧ q

def reduced (B : Set Site) (F : ι → Query) (n : ℕ) :=
  {ω : Config | ∀ i, answer ((stretch (F i).D n).sites \ B)
    (stretch (F i).P n).sites (stretch (F i).Q n).sites (F i).color ω}

variable {F : ι → Query}

theorem reduce (d : Domain U) (loc : Fits U F n) (ok : Unmarked U F n) :
    ω ∈ Query.panel F n ↔ ω ∈ reduced (core U ω) F n := by
  refine forall_congr' fun i => vote_iff.trans ?_
  have h := ok i
  simp only [answer]
  split
  · rename_i c
    simp only [c,ite_true] at h
    exact delete_open d (loc i) h
  rename_i c
  simp only [c] at h
  exact not_congr (delete_closed d (loc i) h.1 h.2)

theorem insensitive (d : Domain U) (loc : Fits U F n) (ok : Unmarked U F n)
    (same : ∀ x ∉ core U ω, ω x = ν x) :
    ω ∈ Query.panel F n ↔ ν ∈ Query.panel F n := by
  have eq : core U ω = core U ν := by
    rw [← full d,← full d]
    exact region_stable Subset.rfl fun _ _ h => same _ (by rwa [← full d])
  rw [reduce d loc ok,reduce d loc ok,← eq]
  exact forall_congr' fun _ => answer_local (fun _ m => same _ m.2)

#print axioms insensitive

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
