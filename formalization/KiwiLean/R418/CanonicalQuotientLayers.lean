import KiwiLean.R418.IntrinsicTranspositionFibres
import KiwiLean.R418.PointPairWitness
import KiwiLean.R418.InvariantQuotientOligomorphy
import KiwiLean.R418.RelativeDecorationSeries

/-! Two genuine automatic layers for any countable closed oligomorphic action:
(1) quotient the literal point-transposition classes, whose true supported groups are
all symmetric; (2) quotient mutual algebraicity, whose fine classes are all finite.
Each nontrivial layer strictly cuts the original finite pair-orbit budget, and each
transfers every weighted ordinary radius upwards through arbitrary twisting. -/
namespace KiwiLean.R418
open Finset OccupiedSetPattern WeightedGraphInflation OmegaShell
universe u
namespace CanonicalLayers
variable {α:Type u} {G:Subgroup (Equiv.Perm α)}

abbrev quotientGroup (D:InvariantBlockSystem G):=finiteAgreementClosure (classAction D).range

theorem lift_cell_radii [Infinite α] (D:InvariantBlockSystem G) (oligo:∀n,Finite (TupleOrbits G α n))
    (index:HasOrdinaryRadii (quotientGroup D)) (localR:∀b:Quotient D.val,HasOrdinaryRadii
      (supportedGroup G (cells (Quotient.mk D.val) b))) : HasOrdinaryRadii G := by
  classical
  obtain ⟨S,cover⟩:=actual_quotient_representatives D oligo
  intro T w pos z hz hz1 seed
  apply relative_decoration_series G (Quotient.mk D.val) (classAction D) (fun _ _=>rfl) index
    (fun s:S=>s.val) _ w pos hz hz1 (fun s=>localR s.val T w pos hz hz1 seed)
  intro c
  obtain ⟨r,hr,g,hit⟩:=cover c
  exact ⟨⟨r,hr⟩,g,hit⟩

theorem swap_quotient_lifts_radii [Countable α] [Infinite α] [DecidableEq α]
    (G:Subgroup (Equiv.Perm α)) (closed:finiteAgreementClosure G=G) (oligo:∀n,Finite (TupleOrbits G α n))
    (index:HasOrdinaryRadii (quotientGroup (IntrinsicTranspositions.blocks G))) : HasOrdinaryRadii G := by
  apply lift_cell_radii _ oligo index
  intro b
  let D:=IntrinsicTranspositions.blocks G
  let C:=cells (Quotient.mk D.val) b
  have symmetry:supportedGroup G C=⊤ := by
    apply top_unique
    intro p _
    exact IntrinsicTranspositions.supported_on_canonical_fibre G closed b p
  change HasOrdinaryRadii (supportedGroup G C)
  rw [symmetry]
  exact (full_symmetric_generated C).hasOrdinaryRadii

theorem algebraic_quotient_lifts_radii [Infinite α] (G:Subgroup (Equiv.Perm α)) (oligo:∀n,Finite (TupleOrbits G α n))
    (index:HasOrdinaryRadii (quotientGroup (IntrinsicAlgebraicity.interalgebraicBlocks G))) : HasOrdinaryRadii G := by
  apply lift_cell_radii _ oligo index
  intro b
  let D:=IntrinsicAlgebraicity.interalgebraicBlocks G
  let C:=cells (Quotient.mk D.val) b
  let : Finite C:=IntrinsicAlgebraicity.finite_interalgebraic_classes G oligo b
  exact (CellularGenerated.finite (supportedGroup G C)).hasOrdinaryRadii

#print axioms swap_quotient_lifts_radii
#print axioms algebraic_quotient_lifts_radii
end CanonicalLayers
end KiwiLean.R418
