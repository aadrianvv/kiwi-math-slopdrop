import KiwiLean.R418.CanonicalQuotientLayers
import KiwiLean.R418.ActionFactor

/-! No external decomposition is supplied. Every countable closed oligomorphic action
has a genuine quotient factor which is finite, or has neither a nontrivial point-swap
nor a pair of mutually algebraic distinct points. All weighted profile radii transfer
back, and the algorithm terminates by the proven strict decrease in binary orbit rank. -/
namespace KiwiLean.R418
open OmegaShell IntrinsicAlgebraicity
universe u
namespace CanonicalLayers
variable {α β γ:Type u}

theorem true_factor {G:Subgroup (Equiv.Perm α)} (D:InvariantBlockSystem G):Factor G (quotientGroup D) :=
  ⟨Quotient.mk D.val,(classAction D).codRestrict (quotientGroup D) (fun g=>le_finiteAgreementClosure _ ⟨g,rfl⟩),
    Quotient.mk_surjective,fun _ _=>rfl⟩

def Reduced (Q:Subgroup (Equiv.Perm β)) : Prop :=
  (∀x y,SwapPair Q x y→x=y) ∧ (∀x y,Algebraic Q x y→Algebraic Q y x→x=y)

def EndsAtReduced (G:Subgroup (Equiv.Perm α)) : Prop :=
  ∃ (β:Type u) (Q:Subgroup (Equiv.Perm β)),Countable β ∧ finiteAgreementClosure Q=Q ∧
    (∀n,Finite (TupleOrbits Q β n)) ∧ (Finite β ∨ Reduced Q) ∧
    Nat.card (RepeatedPairOrbits Q)≤Nat.card (RepeatedPairOrbits G) ∧ Factor G Q ∧
    (HasOrdinaryRadii Q→HasOrdinaryRadii G)

/-- The induction hypothesis runs only on strictly smaller *actual* pair orbit counts.
There is no assumed finite tree, no pre-chosen height and no decomposition premise. -/
theorem exists_canonical_reduced_factor [Countable α] (G:Subgroup (Equiv.Perm α))
    (closed:finiteAgreementClosure G=G) (oligo:∀n,Finite (TupleOrbits G α n)) : EndsAtReduced G := by
  classical
  suffices reduction : ∀n,∀(X:Type u) [Countable X] (H:Subgroup (Equiv.Perm X)),
      finiteAgreementClosure H=H→(∀k,Finite (TupleOrbits H X k))→Nat.card (RepeatedPairOrbits H)=n→EndsAtReduced H by
    exact reduction _ _ G closed oligo rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X cnt H closed oligo hn
    have finish (stop:Finite X ∨ Reduced H):EndsAtReduced H :=
      ⟨X,H,cnt,closed,oligo,stop,le_rfl,Factor.refl _,id⟩
    rcases finite_or_infinite X with f|inf
    · exact finish (Or.inl f)
    let : Infinite X:=inf
    have descend (D:InvariantBlockSystem H) (proper:∃x y,x≠y ∧ D.val.r x y)
        (lift:HasOrdinaryRadii (quotientGroup D)→HasOrdinaryRadii H):EndsAtReduced H:=by
      let Q:=quotientGroup D
      have inc:(classAction D).range≤Q:=le_finiteAgreementClosure _
      have drop:=invariant_quotient_strict_pair_rank oligo D Q inc proper
      obtain ⟨Y,U,countU,closeU,finU,stop,smaller,factor,transfer⟩:=ih _ (drop.trans_eq hn) (Quotient D.val) Q
        (finiteAgreementClosure_idempotent _) (true_quotient_oligomorphic D Q inc oligo) rfl
      exact ⟨Y,U,countU,closeU,finU,stop,smaller.trans drop.le,(true_factor D).trans factor,fun h=>lift (transfer h)⟩
    by_cases swap:∃x y:X,x≠y ∧ SwapPair H x y
    · obtain ⟨x,y,ne,sw⟩:=swap
      exact descend (IntrinsicTranspositions.blocks H) ⟨x,y,ne,(swap_pair_iff H x y).mp sw⟩ (swap_quotient_lifts_radii H closed oligo)
    by_cases alg:∃x y:X,x≠y ∧ Algebraic H x y ∧ Algebraic H y x
    · exact descend (interalgebraicBlocks H) alg (algebraic_quotient_lifts_radii H oligo)
    exact finish (Or.inr ⟨fun x y sw=>by by_contra ne; exact swap ⟨x,y,ne,sw⟩,
      fun x y xy yx=>by by_contra ne; exact alg ⟨x,y,ne,xy,yx⟩⟩)

#print axioms exists_canonical_reduced_factor
end CanonicalLayers
end KiwiLean.R418
