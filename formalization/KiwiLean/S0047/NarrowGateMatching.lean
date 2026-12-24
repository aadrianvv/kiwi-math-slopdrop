import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-! Finite unit-arc integral routing via an ordinary Hall matching. Each arc
has one head-side input stub and one tail-side output stub; matching the
arc's own stubs means it is unused. Supply and demand stubs have no such
neutral option. This removes the need to import a max-flow/min-cut oracle
in the narrow staircase column-assignment proof. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped Classical

variable {V E S D : Type*} [Fintype E] [Fintype S] [Fintype D]
variable [DecidableEq V]

abbrev inlEmb (E X : Type*) : E ↪ E ⊕ X := ⟨Sum.inl,Sum.inl_injective⟩

def leftLoc (head : E→V) (supply : S→V) : E⊕S→V := Sum.elim head supply

def rightLoc (tail : E→V) (demand : D→V) : E⊕D→V := Sum.elim tail demand

def permitted (head tail : E→V) (supply : S→V) (demand : D→V) (a : E⊕S) (b : E⊕D) : Prop :=
  leftLoc head supply a=rightLoc tail demand b ∨ ∃ e : E,a=Sum.inl e ∧ b=Sum.inl e

/-- The neutral (unused) crossing arcs cancel from the Hall constraint.
The hypothesis is the ordinary cut condition written as the count of
head-side stubs within a vertex set that cannot escape through a neutral
match into the complement, compared with available tail-side stubs there.
A balanced matching exists without any integrality premise. -/
theorem stubMatching (head tail : E→V) (supply : S→V) (demand : D→V)
    (balanced : Fintype.card S=Fintype.card D)
    (cut : ∀ X : Finset V,
      (Finset.univ.filter fun a : E⊕S => match a with
        | .inl e => head e∈X ∧ tail e∈X
        | .inr s => supply s∈X).card ≤
      (Finset.univ.filter fun b : E⊕D => rightLoc tail demand b∈X).card) :
    ∃ f : E⊕S ≃ E⊕D,∀ a,permitted head tail supply demand a (f a) := by
  classical
  let rel := permitted head tail supply demand
  let B (a : E⊕S) : Finset (E⊕D) := Finset.univ.filter (rel a)
  have hh (A : Finset (E⊕S)) : A.card≤(A.biUnion B).card := by
    let X:=A.image (leftLoc head supply)
    let C : Finset E := Finset.univ.filter fun e => Sum.inl e∈A ∧ tail e∉X
    let CL:=C.map (inlEmb E S)
    let CR:=C.map (inlEmb E D)
    let R : Finset (E⊕D):=Finset.univ.filter fun b => rightLoc tail demand b∈X
    let I : Finset (E⊕S):=Finset.univ.filter fun a => match a with
      | .inl e=>head e∈X ∧ tail e∈X
      | .inr s=>supply s∈X
    have subCL : CL⊆A := by
      intro a ha
      obtain ⟨e,he,rfl⟩:=Finset.mem_map.mp ha
      exact (Finset.mem_filter.mp he).2.1
    have Rsub : R⊆A.biUnion B := by
      intro b hb
      have hx : rightLoc tail demand b∈X := (Finset.mem_filter.mp hb).2
      obtain ⟨a,ha,he⟩:=Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl he⟩⟩
    have CRsub : CR⊆A.biUnion B := by
      intro b hb
      obtain ⟨e,he,rfl⟩:=Finset.mem_map.mp hb
      exact Finset.mem_biUnion.mpr ⟨Sum.inl e,(Finset.mem_filter.mp he).2.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨e,rfl,rfl⟩⟩⟩
    have disj : Disjoint R CR := by
      rw [Finset.disjoint_left]
      intro b hb hc
      obtain ⟨e,he,rfl⟩:=Finset.mem_map.mp hc
      exact (Finset.mem_filter.mp he).2.2 ((Finset.mem_filter.mp hb).2)
    have subI : A \ CL⊆I := by
      intro a ha
      obtain ⟨hA,hC⟩:=Finset.mem_sdiff.mp ha
      have hx : leftLoc head supply a∈X := Finset.mem_image.mpr ⟨a,hA,rfl⟩
      cases a with
      | inl e=>
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,hx,?_⟩
        by_contra ht
        apply hC
        exact Finset.mem_map.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA,ht⟩,rfl⟩
      | inr s=>exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    have H := (Finset.card_le_card subI).trans (cut X)
    change (A \ CL).card≤R.card at H
    have hCL := Finset.card_le_card subCL
    have P := Finset.card_le_card (Finset.union_subset Rsub CRsub)
    rw [Finset.card_union_of_disjoint disj] at P
    have cL : CL.card=C.card:=Finset.card_map _
    have cR : CR.card=C.card:=Finset.card_map _
    have eq := Finset.card_sdiff_of_subset subCL
    omega
  obtain ⟨f,hfi,hf⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' B).mp hh
  have cards : Fintype.card (E⊕S)=Fintype.card (E⊕D) := by simp [Fintype.card_sum,balanced]
  have hfs : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,cards⟩ |>.2
  refine ⟨Equiv.ofBijective f ⟨hfi,hfs⟩,?_⟩
  intro a
  exact (Finset.mem_filter.mp (hf a)).2

#print axioms stubMatching
end
end KiwiLean.S0047.NarrowGate
