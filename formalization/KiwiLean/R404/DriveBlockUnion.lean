import KiwiLean.R404.DriveBlockFactor

/-! Finite unions of already priced experiments, including different
colour conventions on closed domains with pairwise disjoint interiors. -/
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


open KiwiLean.R404.GPSRoom.Signals

variable {H G : Set Query}

theorem merge_prices (off : ∀ T ∈ H, ∀ U ∈ G, Apart T.D U.D)
    (l : PositivePrices (Query.vote '' H)) (r : PositivePrices (Query.vote '' G)) :
    PositivePrices (Query.vote '' (H ∪ G)) := by
  intro F sub
  let L := F.filter (· ∈ Query.vote '' H)
  let R := F.filter (· ∈ Query.vote '' G)
  have both : F = L ∪ R := by
    ext E
    rw [Set.image_union] at sub
    simp only [Finset.mem_union,Finset.mem_filter,L,R,← and_or_left]
    exact ⟨fun m => ⟨m,sub E m⟩,fun h => h.1⟩
  have eq (n) : common F n = common L n ∩ common R n := by
    rw [both]
    ext ω
    simp only [common,mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_union]
  obtain ⟨a,b,_,_,h⟩ := factor off l r
    (F₁:=L) (F₂:=R) (fun _ m => (Finset.mem_filter.mp m).2)
    (fun _ m => (Finset.mem_filter.mp m).2)
  exact ⟨a*b,h.congr fun n => congrArg Exact.mass (eq n).symm⟩

theorem union_prices [Fintype ι] (A : ι → Set Query)
    (off : ∀ i j, i ≠ j → ∀ T ∈ A i, ∀ U ∈ A j, Apart T.D U.D)
    (p : ∀ i, PositivePrices (Query.vote '' A i)) :
    PositivePrices (Query.vote '' (⋃ i, A i)) := by
  suffices ∀ I : Finset ι, PositivePrices (Query.vote '' (⋃ i ∈ I, A i)) by
    simpa using this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty,Set.image_empty]
    intro F sub
    have e : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun E h => sub E h
    simp only [e,common,Finset.notMem_empty,false_implies,implies_true,Set.ofPred_true]
    exact ⟨_,tendsto_const_nhds⟩
  | @insert i I m ih =>
    rw [Finset.set_biUnion_insert]
    refine merge_prices ?_ (p i) ih
    intro T t U u
    obtain ⟨j,h⟩ := mem_iUnion.mp u
    obtain ⟨a,b⟩ := mem_iUnion.mp h
    exact off i j (fun e => m (e.symm ▸ a)) T t U b

#print axioms union_prices

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
