import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.ActualOrbitExtension

/-! Lift stabilizer-invariant comparisons from the quotient to real
parameters. Oligomorphy of injective tuples alone implies finiteness of
all assignment orbits over a fixed parameter tuple, including overlap.
Every invariant relation is a finite disjunction of actual orbit atoms. -/
namespace KiwiLean.R418
open Finset FirstOrder.Language
variable {α : Type*} (G : Subgroup (_root_.Equiv.Perm α))

theorem finite_assignment_orbits [Infinite α] (τ : Type*) [Fintype τ]
    (oligo : Finite (TupleOrbits G α (Fintype.card τ))) : Finite (Quotient (actionTupleSetoid G τ)) := by
  classical
  let q := Fintype.card τ
  let O := TupleOrbits G α q
  let : Finite O := oligo
  let key (s : O × (τ → Fin q)) : Quotient (actionTupleSetoid G τ) := Quotient.mk _ ((s.1.out : Fin q → α) ∘ s.2)
  apply Finite.of_surjective key
  intro x
  induction x using Quotient.inductionOn with
  | _ v =>
    let S := univ.image v
    obtain ⟨U,hinc,hs⟩ := Infinite.exists_superset_card_eq S q ((card_image_le (s := univ) (f := v)).trans (by simp [q]))
    let e := U.equivFinOfCardEq hs
    let u : Fin q ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
    let addr (j : τ) : Fin q := e ⟨v j,hinc (mem_image_of_mem v (mem_univ j))⟩
    have atAddr (j : τ) : u (addr j)=v j := congrArg Subtype.val (e.symm_apply_apply _)
    let o : O := Quotient.mk _ u
    have H : Quotient.mk (MulAction.orbitRel G (Fin q ↪ α)) o.out = Quotient.mk _ u := o.out_eq
    obtain ⟨g,hg⟩ := Quotient.exact H
    refine ⟨(o,addr),Eq.symm (Quotient.sound (show MatchOrbit G ∅ v ((o.out : Fin q → α) ∘ addr) from ?_))⟩
    refine ⟨g.val,g.property,by simp,?_⟩
    intro j
    rw [← atAddr j]
    exact DFunLike.congr_fun hg _

variable {τ β : Type*} [Fintype β]

noncomputable def parameterEntries (b : β → α) : Finset α := by classical exact univ.image b

def namedTupleSetoid (b : β → α) (τ : Type*) : Setoid (τ → α) where
  r := MatchOrbit G (parameterEntries b)
  iseqv := ⟨fun x => MatchOrbit.refl G (parameterEntries b) x,fun h => h.symm,fun h k => h.trans k⟩

theorem match_after_naming (b : β → α) (v w : τ → α) :
    MatchOrbit G ∅ (Sum.elim b v) (Sum.elim b w) ↔ MatchOrbit G (parameterEntries b) v w := by
  classical
  constructor
  · rintro ⟨g,hg,_,hm⟩
    refine ⟨g,hg,?_,fun i => hm (Sum.inr i)⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show x∈univ.image b from hx)
    exact hm (Sum.inl j)
  · rintro ⟨g,hg,fix,move⟩
    refine ⟨g,hg,by simp,?_⟩
    rintro (j|i)
    · exact fix _ (mem_image_of_mem b (mem_univ j))
    · exact move i

theorem finite_named_orbits [Infinite α] (b : β → α) (τ : Type*) [Fintype τ]
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) : Finite (Quotient (namedTupleSetoid G b τ)) := by
  let : Finite (Quotient (actionTupleSetoid G (β ⊕ τ))) := finite_assignment_orbits G (β ⊕ τ) (oligo _)
  let join : Quotient (namedTupleSetoid G b τ) → Quotient (actionTupleSetoid G (β ⊕ τ)) :=
    Quotient.map (Sum.elim b) (fun v w h => (match_after_naming G b v w).mpr h)
  apply Finite.of_injective join
  intro x y he
  induction x using Quotient.inductionOn with
  | _ v =>
    induction y using Quotient.inductionOn with
    | _ w => exact Quotient.sound ((match_after_naming G b v w).mp (Quotient.exact he))

/-- A single formula over *exactly the given parameter slots*, not a
possibly infinitary disjunction or parameters in an extension. -/
theorem formula_of_parameter_invariance [Infinite α] (b : β → α) [Fintype τ]
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (R : (τ → α) → Prop)
    (inv : ∀ v w, MatchOrbit G (parameterEntries b) v w → (R v ↔ R w)) :
    ∃ φ : (actionLanguage G).Formula (β ⊕ τ), ∀ v, φ.Realize (Sum.elim b v) ↔ R v := by
  let O := Quotient (namedTupleSetoid G b τ)
  let : Finite O := finite_named_orbits G b τ oligo
  let P := {o : O // R o.out}
  let test (o : P) := orbitAtom G (Sum.elim b o.val.out)
  refine ⟨Formula.iSup test,?_⟩
  intro v
  rw [Formula.realize_iSup]
  constructor
  · rintro ⟨o,hs⟩
    have hm := (match_after_naming G b o.val.out v).mp ((realize_orbitAtom G _ _).mp hs)
    exact (inv _ _ hm).mp o.property
  · intro rv
    let o : O := Quotient.mk _ v
    have ok : MatchOrbit G (parameterEntries b) o.out v := Quotient.exact (show Quotient.mk (namedTupleSetoid G b τ) o.out = Quotient.mk _ v from o.out_eq)
    let p : P := ⟨o,(inv _ _ ok).mpr rv⟩
    exact ⟨p,(realize_orbitAtom G _ _).mpr ((match_after_naming G b _ _).mpr ok)⟩

#print axioms finite_named_orbits
#print axioms formula_of_parameter_invariance
end KiwiLean.R418
