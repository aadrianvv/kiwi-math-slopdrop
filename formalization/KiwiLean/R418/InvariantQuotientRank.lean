import KiwiLean.R418.OmegaPartitionCongruences

/-! A nontrivial genuine quotient strictly lowers the finite orbital rank, including
when the quotient image itself is not closed. A diagonal word and an off-diagonal word
inside the same block cannot share their original orbit, but their images coincide.
This gives a real well-founded budget for recursive canonical quotient descent. -/
namespace KiwiLean.R418
open Finset
universe u
namespace OmegaShell
variable {α:Type u} {G:Subgroup (Equiv.Perm α)}

noncomputable def pairProjection (D:InvariantBlockSystem G) (Q:Subgroup (Equiv.Perm (Quotient D.val)))
    (contain:(classAction D).range≤Q) : RepeatedPairOrbits G → RepeatedPairOrbits Q :=
  Quotient.map (fun v i=>Quotient.mk D.val (v i)) (by
    rintro a b ⟨g,hg,_,move⟩
    let h:G:=⟨g,hg⟩
    exact ⟨classAction D h,contain ⟨h,rfl⟩,by simp,fun i=>congrArg (Quotient.mk D.val) (move i)⟩)

theorem pair_projection_surjective (D:InvariantBlockSystem G) (Q:Subgroup (Equiv.Perm (Quotient D.val)))
    (contain:(classAction D).range≤Q) : Function.Surjective (pairProjection D Q contain) := by
  intro o
  induction o using Quotient.inductionOn with
  | _ v =>
    refine ⟨Quotient.mk _ (fun i=>(v i).out),?_⟩
    exact congrArg (Quotient.mk (actionTupleSetoid Q (Fin 2))) (funext fun i=>(v i).out_eq)

theorem pair_projection_not_injective (D:InvariantBlockSystem G) (Q:Subgroup (Equiv.Perm (Quotient D.val)))
    (contain:(classAction D).range≤Q) {x y:α} (ne:x≠y) (same:D.val.r x y) :
    ¬Function.Injective (pairProjection D Q contain) := by
  intro inject
  let a:Fin 2→α:=fun _=>x
  let b:Fin 2→α:=Fin.cases x (fun _=>y)
  have he:pairProjection D Q contain (Quotient.mk _ a)=pairProjection D Q contain (Quotient.mk _ b) := by
    apply congrArg (Quotient.mk (actionTupleSetoid Q (Fin 2)))
    funext j
    induction j using Fin.cases with
    | zero => rfl
    | succ i => exact Quotient.sound same
  obtain ⟨g,_,_,hm⟩ := (show MatchOrbit G ∅ a b from Quotient.exact (inject he))
  exact ne ((hm 0).symm.trans (hm 1))

/-- Taking any genuine nontrivial invariant equivalence quotient drops the number
of *all* two-point orbit types strictly, even without any transitivity/closedness on
the given action. This explicit rank is available for further recognition arguments. -/
theorem invariant_quotient_strict_pair_rank [Infinite α] (oligo:∀n,Finite (TupleOrbits G α n))
    (D:InvariantBlockSystem G) (Q:Subgroup (Equiv.Perm (Quotient D.val))) (contain:(classAction D).range≤Q)
    (collapsed:∃x y,x≠y ∧ D.val.r x y) : Nat.card (RepeatedPairOrbits Q)<Nat.card (RepeatedPairOrbits G) := by
  let : Finite (RepeatedPairOrbits G):=finite_assignment_orbits G (Fin 2) (oligo _)
  let : Finite (RepeatedPairOrbits Q):=Finite.of_surjective _ (pair_projection_surjective D Q contain)
  let : Fintype (RepeatedPairOrbits G):=Fintype.ofFinite _
  let : Fintype (RepeatedPairOrbits Q):=Fintype.ofFinite _
  obtain ⟨x,y,ne,same⟩:=collapsed
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_surjective_not_injective _
    (pair_projection_surjective D Q contain) (pair_projection_not_injective D Q contain ne same)

#print axioms pair_projection_not_injective
#print axioms invariant_quotient_strict_pair_rank
end OmegaShell
end KiwiLean.R418
