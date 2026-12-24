import KiwiLean.P25a.CodingCriteria

/-! R407. Pass to the automorphism group of an actual structure.
Oligomorphy gives finitely many realized tuple types, hence single
isolating formulas and a one-point extension property. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 FirstOrder FirstOrder.Language
open scoped FirstOrder
set_option autoImplicit false

def automorphisms (L : Language) (α : Type*) [L.Structure α] : GroupOn α where
  carrier := {g | ∃ e : α ≃[L] α, e.toEquiv = g}
  one_mem' := ⟨Language.Equiv.refl L α,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨e,rfl⟩ ⟨f,rfl⟩
    exact ⟨e.comp f,rfl⟩
  inv_mem' := by
    rintro _ ⟨e,rfl⟩
    exact ⟨e.symm,rfl⟩

variable {α σ τ : Type*} {L : Language} [L.Structure α]

theorem automorphisms_closed (L : Language) (M : Type*) [L.Structure M] :
    Closed (automorphisms L M) := by
  classical
  refine le_antisymm ?_ (le_finiteAgreementClosure _)
  intro g approx
  refine ⟨{ toEquiv := g
            map_fun' := ?_
            map_rel' := ?_ },rfl⟩
  · intro n F u
    let a := Structure.funMap F u
    obtain ⟨_,⟨e,rfl⟩,move⟩ := approx (insert a (univ.image u))
    have eq : g ∘ u = e ∘ u := funext fun i =>
      (move _ (mem_insert_of_mem (mem_image_of_mem u (mem_univ i)))).symm
    change g a = Structure.funMap F (g ∘ u)
    rw [eq,← move _ (mem_insert_self _ _)]
    exact e.map_fun' F u
  intro n R u
  obtain ⟨_,⟨e,rfl⟩,move⟩ := approx (univ.image u)
  have eq : g ∘ u = e ∘ u := funext fun i => (move _ (mem_image_of_mem u (mem_univ i))).symm
  change Structure.RelMap R (g ∘ u) ↔ _
  rw [eq]
  exact e.map_rel' R u

def SameType (L : Language) {M : Type*} [L.Structure M] (x y : τ → M) :=
  ∀ φ : L.Formula τ, φ.Realize x ↔ φ.Realize y

namespace SameType
variable {x y : τ → α}

theorem symm (e : SameType L x y) : SameType L y x := fun φ => (e φ).symm

theorem pull (e : SameType L x y) (f : σ → τ) : SameType L (x ∘ f) (y ∘ f) := by
  intro φ
  simpa only [Formula.realize_relabel] using e (φ.relabel f)

theorem agree (e : SameType L x y) (i j : τ) : x i = x j ↔ y i = y j := by
  simpa only [Formula.realize_equal,Term.realize_var] using
    e ((Term.var i).equal (Term.var j))

theorem of_match (m : MatchOrbit (automorphisms L α) ∅ x y) : SameType L x y := by
  obtain ⟨_,⟨g,rfl⟩,_,d⟩ := m
  have eq : y = g ∘ x := (funext d).symm
  intro φ
  rw [eq]
  exact (StrongHomClass.realize_formula g φ).symm

variable [Infinite α] (oligo : ∀ n, Finite (TupleOrbits (automorphisms L α) α n))
include oligo

theorem isolate [Fintype τ] (u : τ → α) :
    ∃ φ : L.Formula τ, φ.Realize u ∧ ∀ v, φ.Realize v → SameType L u v := by
  classical
  let G := automorphisms L α
  let Q := Quotient (actionTupleSetoid G τ)
  let _ : Finite Q := finite_assignment_orbits G τ (oligo _)
  let Bad := {q : Q // ¬SameType L u q.out}
  have sep (q : Bad) : ∃ φ : L.Formula τ, φ.Realize u ∧ ¬ φ.Realize q.val.out := by
    by_contra! no
    apply q.property
    intro φ
    exact ⟨no φ,fun e => Classical.byContradiction (fun nu =>
      (Formula.realize_not.mp (no φ.not (Formula.realize_not.mpr nu))) e)⟩
  choose t pos neg using sep
  refine ⟨Formula.iInf t,Formula.realize_iInf.mpr pos,?_⟩
  intro v hit
  let q : Q := Quotient.mk _ v
  have same : SameType L q.out v := of_match (Quotient.exact
    (show Quotient.mk (actionTupleSetoid G τ) q.out = Quotient.mk _ v from q.out_eq))
  have ok : SameType L u q.out := by
    by_contra bad
    exact neg ⟨q,bad⟩ ((same _).mpr (Formula.realize_iInf.mp hit ⟨q,bad⟩))
  exact fun φ => (ok φ).trans (same φ)

theorem extend [Fintype τ] (e : SameType L x y) (a : α) :
    ∃ b, SameType L (Sum.elim x (fun _ : Unit => a)) (Sum.elim y (fun _ => b)) := by
  obtain ⟨φ,p,force⟩ := isolate oligo (Sum.elim x (fun _ : Unit => a))
  have ok := (e (φ.iExs Unit)).mp (Formula.realize_iExs.mpr ⟨fun _ => a,p⟩)
  obtain ⟨t,ht⟩ := Formula.realize_iExs.mp ok
  have eq : (fun _ : Unit => t ()) = t := by ext u; cases u; rfl
  exact ⟨t (),by rw [eq]; exact force _ ht⟩

end SameType
#print axioms automorphisms_closed
#print axioms SameType.extend
end KiwiLean.P25a
