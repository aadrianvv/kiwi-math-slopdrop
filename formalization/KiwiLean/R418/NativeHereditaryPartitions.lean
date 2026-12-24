import KiwiLean.R418.OmegaPartitionCongruences
import KiwiLean.R418.RelativeDecorationSeries

/-! A coordinate-free finite-rank hereditary omega-partition on genuine invariant
congruences of the domain. The local action is the extension-by-identity group on the
actual congruence class. The only internal motions supplied are independent single-sort
motions as pointwise statements on original points. -/
namespace KiwiLean.R418
open OccupiedSetPattern WeightedGraphInflation
universe u
namespace OmegaShell

/-- At each step, the finitely many coarse sorts are *not* representatives of
fine-block orbits. Those representatives, and the large group on the fine indices,
are separately deduced from individual supported permutations. -/
inductive HereditaryNativePartition : {α : Type u} → Subgroup (Equiv.Perm α) → Prop
  | finite {α : Type u} [Finite α] (G : Subgroup (Equiv.Perm α)) : HereditaryNativePartition G
  | step {α κ : Type u} [Finite κ] {G:Subgroup (Equiv.Perm α)} (D:InvariantBlockSystem G)
      (s:Quotient D.val→Option κ) [Finite (Exceptional s)] [∀i,Countable (SortFibre s i)]
      [∀i,Infinite (SortFibre s i)] (raw:OriginalShellMoves D s)
      (children:∀r:Quotient D.val,HereditaryNativePartition (supportedGroup G (cells (Quotient.mk D.val) r))) :
      HereditaryNativePartition G

private theorem relative_of_actual_reps {α β:Type u} {G:Subgroup (Equiv.Perm α)} (π:α→β) (ρ:G→*Equiv.Perm β)
    (comm:∀g:G,∀x,π (g.val x)=ρ g (π x)) (C:CellularGenerated (finiteAgreementClosure ρ.range))
    (reps:∃S:Finset β,∀b,∃r∈S,∃g:G,ρ g b=r)
    (localProof:∀r:β,OmegaPartitionedAction (supportedGroup G (cells π r))) : OmegaPartitionedAction G := by
  obtain ⟨S,hS⟩:=reps
  let c:S→β:=Subtype.val
  have covers (b:β):∃i:S,∃g:G,ρ g b=c i := by
    obtain ⟨r,hr,g,hg⟩:=hS b
    exact ⟨⟨r,hr⟩,g,hg⟩
  exact OmegaPartitionedAction.step π ρ comm C c covers (fun i=>localProof i.val)

/-- The transition from the native spatial partition to the orbit-series induction
requires no bound on local spectra, no choice of coherent lifts, and no coordinated
identification of fine fibres. -/
theorem HereditaryNativePartition.to_relative {α : Type u} {G:Subgroup (Equiv.Perm α)}
    (H:HereditaryNativePartition G) : OmegaPartitionedAction G := by
  induction H with
  | finite G => exact .finite G
  | step D s raw _ ih =>
    have reduction := original_partition_index_action D s raw
    exact relative_of_actual_reps (Quotient.mk D.val) (classAction D) (fun _ _=>rfl) reduction.1 reduction.2 ih

theorem HereditaryNativePartition.ordinary_radii {α : Type u} {G:Subgroup (Equiv.Perm α)}
    (H:HereditaryNativePartition G) : HasOrdinaryRadii G := H.to_relative.hasOrdinaryRadii

#print axioms HereditaryNativePartition.to_relative
#print axioms HereditaryNativePartition.ordinary_radii
end OmegaShell
end KiwiLean.R418
