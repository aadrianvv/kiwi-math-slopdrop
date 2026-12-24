import KiwiLean.R418.FiniteInvariantFormulas
import Mathlib.ModelTheory.Types

/-! A finite arity in every model of the genuine canonical complete theory is covered by
finitely many orbit atoms from the original action. Each one decides the complete type,
not just the atomic diagram in the original model. This supplies the finite-type input
of the usual countable-categoricity criterion without assuming saturation of the action. -/
namespace KiwiLean.R418
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
open scoped FirstOrder
variable {α M N : Type*} {L : Language} [L.Structure M] [L.Structure N]

private theorem realizes_universal_closure {τ : Type*} [Finite τ] (φ : L.Formula τ) (D : Type*) [L.Structure D] :
    D ⊨ ((φ.relabel (Sum.inr : τ→Empty⊕τ)).iAlls τ : L.Sentence) ↔ ∀ b : τ→D,φ.Realize b := by
  simp only [Sentence.Realize,Formula.realize_iAlls,Formula.realize_relabel,Sum.elim_comp_inr]

private theorem realize_universal_transfer {τ : Type*} [Finite τ] [N ⊨ L.completeTheory M]
    (φ : L.Formula τ) (h : ∀ a : τ→M,φ.Realize a) : ∀ b : τ→N, φ.Realize b := by
  let ψ : L.Sentence := (φ.relabel (Sum.inr : τ→Empty⊕τ)).iAlls τ
  exact (realizes_universal_closure φ N).mp ((realize_iff_of_model_completeTheory M N ψ).mpr ((realizes_universal_closure φ M).mpr h))

variable (G : Subgroup (_root_.Equiv.Perm α))

/-- A single named orbit decides the whole type in every elementary equivalent model. -/
theorem canonical_orbit_atom_isolates (τ : Type*) [Fintype τ]
    (N : Type*) [(actionLanguage G).Structure N] [N ⊨ (actionLanguage G).completeTheory α]
    (o : Quotient (actionTupleSetoid G τ)) (b : τ→N) (atO : (orbitAtom G o.out).Realize b) :
    ∀ φ : (actionLanguage G).Formula τ,φ.Realize b ↔ φ.Realize o.out := by
  classical
  have forces (φ : (actionLanguage G).Formula τ) (ok : φ.Realize o.out) : φ.Realize b := by
    have onA (v : τ→α) : ((orbitAtom G o.out).imp φ).Realize v := Formula.realize_imp.mpr (fun hm=>((same_formulas_iff_match G _ _).mpr ((realize_orbitAtom G _ _).mp hm) φ).mp ok)
    exact Formula.realize_imp.mp (realize_universal_transfer (M:=α) (N:=N) _ onA b) atO
  intro φ
  refine ⟨?_,forces φ⟩
  intro yes
  by_contra no
  exact (Formula.realize_not.mp (forces φ.not (Formula.realize_not.mpr no))) yes

/-- The same finite tuple partition, not a different partition in each model.
An original orbit atom already decides every formula in *all* models of the theory. -/
theorem canonical_model_tuple_type [Infinite α] (oligo : ∀n,Finite (TupleOrbits G α n))
    (τ : Type*) [Fintype τ] (N : Type*) [(actionLanguage G).Structure N]
    [N ⊨ (actionLanguage G).completeTheory α] (b : τ→N) :
    ∃ o : Quotient (actionTupleSetoid G τ), ∀φ : (actionLanguage G).Formula τ, φ.Realize b ↔ φ.Realize o.out := by
  classical
  let O := Quotient (actionTupleSetoid G τ)
  let : Finite O := finite_assignment_orbits G τ (oligo _)
  let atom (o : O) := orbitAtom G o.out
  let all := Formula.iSup atom
  have covers (v : τ→α) : all.Realize v := by
    let o : O := Quotient.mk _ v
    exact Formula.realize_iSup.mpr ⟨o,(realize_orbitAtom G _ _).mpr (Quotient.exact (show Quotient.mk (actionTupleSetoid G τ) o.out=Quotient.mk _ v from o.out_eq))⟩
  obtain ⟨o,atO⟩ := Formula.realize_iSup.mp (realize_universal_transfer (M:=α) (N:=N) all covers b)
  refine ⟨o,?_⟩
  exact canonical_orbit_atom_isolates G τ N o b atO

/-- Every finite-arity complete type in mathlib's actual type space is represented
by a tuple from the original action. In particular there are genuinely finitely many. -/
theorem finite_canonical_complete_types [Infinite α] (oligo : ∀n,Finite (TupleOrbits G α n)) (τ : Type*) [Fintype τ] :
    Finite (((actionLanguage G).completeTheory α).CompleteType τ) := by
  classical
  let O := Quotient (actionTupleSetoid G τ)
  let T := (actionLanguage G).completeTheory α
  let : Finite O := finite_assignment_orbits G τ (oligo _)
  apply Finite.of_surjective (fun o : O=>T.typeOf o.out)
  intro p
  obtain ⟨D,v,rv⟩ := Theory.exists_modelType_is_realized_in T p
  obtain ⟨o,eq⟩ := canonical_model_tuple_type G oligo τ D v
  refine ⟨o,?_⟩
  rw [←rv]
  exact SetLike.ext (fun φ=>by simp only [CompleteType.mem_typeOf]; exact (eq _).symm)

#print axioms canonical_model_tuple_type
#print axioms finite_canonical_complete_types
end KiwiLean.R418
