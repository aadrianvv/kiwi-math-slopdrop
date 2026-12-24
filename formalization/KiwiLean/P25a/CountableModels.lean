import KiwiLean.P25a.TypeTransport

/-! R407. Oligomorphy implies that the isolated tuple types of the
original structure cover all tuples in every model. Existential
transfer extends finite matches in either direction. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 FirstOrder FirstOrder.Language
open scoped FirstOrder
set_option autoImplicit false

universe u
variable {α M N : Type u} {σ τ : Type*} {L : Language}
    [L.Structure α] [L.Structure M] [L.Structure N]

def Agree (L : Language) {U V : Type*} [L.Structure U] [L.Structure V]
    (x : τ → U) (y : τ → V) := ∀ φ : L.Formula τ, φ.Realize x ↔ φ.Realize y

namespace Agree

variable {x : τ → M} {y : τ → N}

theorem symm (e : Agree L x y) : Agree L y x := fun φ => (e φ).symm

theorem pull (e : Agree L x y) (f : σ → τ) : Agree L (x ∘ f) (y ∘ f) := by
  intro φ
  simpa only [Formula.realize_relabel] using e (φ.relabel f)

theorem agree (e : Agree L x y) (i j : τ) : x i = x j ↔ y i = y j := by
  simpa only [Formula.realize_equal,Term.realize_var] using
    e ((Term.var i).equal (Term.var j))

variable [M ⊨ L.completeTheory α] [N ⊨ L.completeTheory α]

private theorem transfer [Finite τ] {φ : L.Formula τ}
    (all : ∀ a : τ → α, φ.Realize a) : ∀ b : τ → M, φ.Realize b := by
  let ψ : L.Sentence := (φ.relabel (Sum.inr : τ → Empty ⊕ τ)).iAlls τ
  have eq (U : Type u) [L.Structure U] : U ⊨ ψ ↔ ∀ b : τ → U, φ.Realize b := by
    simp only [ψ,Sentence.Realize,Formula.realize_iAlls,Formula.realize_relabel,Sum.elim_comp_inr]
  exact (eq M).mp ((realize_iff_of_model_completeTheory α M ψ).mpr ((eq α).mpr all))

variable [Infinite α] (oligo : ∀ n, Finite (TupleOrbits (automorphisms L α) α n))
include oligo

theorem isolate [Fintype τ] (u : τ → M) :
    ∃ φ : L.Formula τ, φ.Realize u ∧ ∀ v : τ → N, φ.Realize v → Agree L u v := by
  classical
  let G := automorphisms L α
  let O := Quotient (actionTupleSetoid G τ)
  let _ : Finite O := finite_assignment_orbits G τ (oligo _)
  choose t pos force using fun q : O => SameType.isolate oligo q.out
  have cover (v : τ → α) : (Formula.iSup t).Realize v := by
    let q : O := Quotient.mk _ v
    have same := SameType.of_match (L := L) (x := q.out) (y := v) (Quotient.exact
      (show Quotient.mk (actionTupleSetoid G τ) q.out = Quotient.mk _ v from q.out_eq))
    exact Formula.realize_iSup.mpr ⟨q,(same _).mp (pos q)⟩
  obtain ⟨q,hq⟩ := Formula.realize_iSup.mp (transfer cover u)
  have read (U : Type u) [L.Structure U] [U ⊨ L.completeTheory α] (v : τ → U)
      (hv : (t q).Realize v) (φ : L.Formula τ) : φ.Realize q.out ↔ φ.Realize v := by
    have imp (θ : L.Formula τ) (good : θ.Realize q.out) : θ.Realize v := by
      have always (a : τ → α) : ((t q).imp θ).Realize a :=
        Formula.realize_imp.mpr fun h => (force q a h _).mp good
      exact Formula.realize_imp.mp (transfer always v) hv
    exact ⟨imp φ,fun h => Classical.byContradiction fun no =>
      Formula.realize_not.mp (imp φ.not (Formula.realize_not.mpr no)) h⟩
  exact ⟨t q,hq,fun v hv φ => (read M u hq φ).symm.trans (read N v hv φ)⟩

theorem extend [Fintype τ] (e : Agree L x y) (a : M) :
    ∃ b, Agree L (Sum.elim x (fun _ : Unit => a)) (Sum.elim y (fun _ => b)) := by
  obtain ⟨φ,p,force⟩ := isolate (N := N) oligo (Sum.elim x (fun _ : Unit => a))
  have ok := (e (φ.iExs Unit)).mp (Formula.realize_iExs.mpr ⟨fun _ => a,p⟩)
  obtain ⟨t,ht⟩ := Formula.realize_iExs.mp ok
  have eq : (fun _ : Unit => t ()) = t := by ext u; cases u; rfl
  exact ⟨t (),by rw [eq]; exact force _ ht⟩

end Agree
#print axioms Agree.extend
end KiwiLean.P25a
