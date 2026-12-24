import KiwiLean.R418.InfiniteContact
import KiwiLean.R418.NestedFibres
import KiwiLean.R418.ContactOrder
import KiwiLean.R418.CounterexampleResidual

/-!
# Cameron's two exponential orbital-growth limits

A countably infinite, stable, closed oligomorphic action of finite
lower normalized tuple growth cannot be reduced. Each contact fibre
would be infinite, so it would contain an indiscernible set over
its finite defining parameters. The new contact fibres are proper
subsets of the old one. Iteration contradicts stability.

The existing reduction of a counterexample to such an action now
gives both limits on every infinite set, without countability,
closedness or a supplied classification theorem.
-/

set_option autoImplicit false

namespace KiwiLean.R418

open Filter
open scoped NNReal ENNReal Topology

namespace CanonicalLayers

open Finset StronglyMinimalAction

variable {α : Type*} [Countable α] [Infinite α] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)}

private theorem descend (H : Tame G) (closed : finiteAgreementClosure G = G) (red : Reduced G)
    {A : Set α} (row : Row G A) {a : α} (ha : a ∈ A) :
    ∃ B, Row G B ∧ ∃ b ∈ B, fibre G B b ⊂ fibre G A a := by
  obtain ⟨S,sub,card⟩ := row.large.exists_subset_card_eq 4
  have inv (g : G) (fg : Fixes G (insert a S) g) (y : α) :
      y ∈ fibre G A a ↔ g.val y ∈ fibre G A a := by
    have ga := fg a (mem_insert_self _ _)
    have mv := H.move row S card sub ha g (fixes_of_subset G fg (subset_insert _ _))
      (ga.symm ▸ ha) y
    rwa [ga,iff_comm] at mv
  obtain ⟨I,inside,ind⟩ := exists_set_inside_stable_region G H.oligo H.low H.stable
    (insert a S) _ (H.infinite closed red row ha) inv
  let B := Set.range I
  have right : Row G B :=
    ⟨Set.infinite_range_of_injective I.injective,fun n p q => (ind n p q).mono (empty_subset _)⟩
  have le : B ⊆ fibre G A a := by
    rintro _ ⟨i,rfl⟩
    exact inside i
  obtain ⟨b,hb,c,hc,ne⟩ := right.large.nontrivial
  exact ⟨B,right,b,hb,Set.ssubset_iff_exists.mpr
    ⟨H.nested row right ha le S card sub ind,c,le hc,H.internal right hc ne.symm⟩⟩

theorem Tame.not_reduced (H : Tame G) (closed : finiteAgreementClosure G = G) :
    ¬Reduced G := by
  classical
  intro red
  obtain ⟨I,_,ind⟩ := exists_set_inside_stable_region G H.oligo H.low H.stable
    ∅ Set.univ Set.infinite_univ (fun _ _ _ => Iff.rfl)
  let X := {s : Set α // ∃ A, Row G A ∧ ∃ a ∈ A, s = fibre G A a}
  let start : X := ⟨fibre G (Set.range I) (I 0),Set.range I,
    ⟨Set.infinite_range_of_injective I.injective,ind⟩,I 0,Set.mem_range_self _,rfl⟩
  have step (s : X) : ∃ t : X, t.val ⊂ s.val := by
    obtain ⟨A,row,a,ha,e⟩ := s.property
    obtain ⟨B,right,b,hb,lt⟩ := descend H closed red row ha
    exact ⟨⟨_,B,right,b,hb,rfl⟩,e.symm ▸ lt⟩
  choose next lt using step
  let seq : ℕ → X := Nat.rec start (fun _ x => next x)
  apply H.no_chain (fun i => (seq i).val) _ (fun i => lt (seq i))
  intro i
  obtain ⟨A,row,a,ha,e⟩ := (seq i).property
  rw [e]
  exact H.name row ha

#print axioms Tame.not_reduced

end CanonicalLayers

open CanonicalLayers

/-- Both the factorial-normalized ordered-tuple rate and the ordinary
unordered-set rate have extended exponential limits. -/
theorem cameron_limits {α : Type*} [Infinite α] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀ n, Finite (TupleOrbits G α n)) :
    (∃ A : ℝ≥0∞, Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 A)) ∧
    (∃ B : ℝ≥0∞, 1 ≤ B ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 B)) := by
  classical
  by_contra fails
  obtain ⟨β,R,count,inf,cl,fin,low,_,red,stable,_⟩ :=
    counterexample_yields_nonminimal_reduced_core G oligo fails
  let _ : Countable β := count
  let _ : Infinite β := inf
  exact Tame.not_reduced (G := R) ⟨fin,low,stable⟩ cl red

#print axioms cameron_limits

end KiwiLean.R418
