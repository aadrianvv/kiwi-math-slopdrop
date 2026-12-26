import KiwiLean.R404.DriveCollarInner
import KiwiLean.R404.RingRoughFreePanel

/-! Use the patch formula on literal signed segment tests at any mesh.
The local domain may meet a board only if it lies entirely in it. -/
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

def answer (V P Q : Set Site) (b : Bool) (ω : Config) :=
  if b then Collar.link V P Q ω else ¬ Collar.link V P Q (flipColors ω)

theorem vote_iff :
    ω ∈ T.vote n ↔ answer (stretch T.D n).sites (stretch T.P n).sites
      (stretch T.Q n).sites T.color ω := by
  cases h : T.color <;> simp [Query.vote,h,event,signed,openPath,answer,Collar.link,across,
    openSites,flipColors,inter_comm]

theorem answer_local (same : ∀ x ∈ V, ω x = ν x) {b : Bool} :
    answer V P Q b ω ↔ answer V P Q b ν := by
  unfold answer
  split
  · exact link_local same
  exact not_congr (link_local (V:=V) (fun _ m => congrArg Bool.not (same _ m)))

def read (B V P Q : Set Site) (b : Bool) (ω ν : Config) :=
  if B.Nonempty ∧ B ⊆ V then
    if b then white V B P Q ω ν else ¬ black V B P Q ω ν
  else answer V P Q b ω

theorem read_iff (d : Domain U) (loc : U ⊆ V ∨ Disjoint U V) (b : Bool) :
    answer V P Q b (refresh (core U ω) ω ν) ↔ read (core U ω) V P Q b ω ν := by
  unfold read
  split
  · rename_i h
    have sub : U ⊆ V := loc.resolve_right fun off => by
      obtain ⟨x,m⟩ := h.1
      exact disjoint_left.mp off (core_subset _ _ m) (h.2 m)
    have r := (ring d h.1).extend sub
    unfold answer
    split
    · exact open_inside r
    exact not_congr (closed_inside r)
  rename_i h
  apply answer_local
  intro x mem
  apply refresh_out
  intro m
  rcases loc with sub|off
  · exact h ⟨⟨x,m⟩,(core_subset _ _).trans sub⟩
  exact disjoint_left.mp off (core_subset _ _ m) mem

def splitPanel (U : Set Site) (F : ι → Query) (n : ℕ) :=
  {x : Config × Config | ∀ i, read (core U x.1) (stretch (F i).D n).sites
    (stretch (F i).P n).sites (stretch (F i).Q n).sites (F i).color x.1 x.2}

def Fits (U : Set Site) (F : ι → Query) (n : ℕ) :=
  ∀ i, U ⊆ (stretch (F i).D n).sites ∨ Disjoint U (stretch (F i).D n).sites

theorem panel_iff {F : ι → Query} (d : Domain U) (loc : Fits U F n) :
    renew U Uᶜ ⁻¹' Query.panel F n = splitPanel U F n := by
  ext x
  simp only [mem_preimage,renew,full d,Query.panel,splitPanel,mem_ofPred_eq]
  exact forall_congr' fun i => vote_iff.trans (read_iff d (loc i) _)

#print axioms panel_iff

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
