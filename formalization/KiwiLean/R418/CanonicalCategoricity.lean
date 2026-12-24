import KiwiLean.R418.CanonicalFiniteTypes
import KiwiLean.R418.CanonicalAutomorphisms
import Mathlib.ModelTheory.PartialEquiv

/-! Oligomorphy of a true action gives ω-categoricity of its actual canonical theory. The
back-and-forth takes place between arbitrary countable models, not just between copies of an
already chosen model. This supplies the remaining ambient standard hypotheses for application
of the independent Bodor classification; it does not assert that classification. -/
namespace KiwiLean.R418
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open scoped FirstOrder Cardinal
variable {α M N : Type*} (G : Subgroup (_root_.Equiv.Perm α)) [Infinite α]
local instance action_relational : (actionLanguage G).IsRelational := fun _=>inferInstanceAs (IsEmpty Empty)

/-- A tuple recording a finite substructure, and any tuple of the same complete type,
canonically determine a strong embedding of that substructure into the second model.
The tuple may repeat. -/
private theorem embedding_of_enumeration {L : Language} [L.IsRelational] [L.Structure M] [L.Structure N]
    {τ : Type*} (S : L.Substructure M) (x : τ→S) (y : τ→N) (onto : Function.Surjective x)
    (eq : ∀φ:L.Formula τ, φ.Realize (Subtype.val ∘x) ↔ φ.Realize y) :
    ∃f:S↪[L]N,∀i,f (x i)=y i := by
  classical
  choose pre inv using onto
  let g (s : S) := y (pre s)
  have ident (i j : τ) : (x i=x j) ↔ y i=y j := by
    have H := eq ((Term.var i).equal (Term.var j))
    rw [Formula.realize_equal,Formula.realize_equal] at H
    exact Subtype.ext_iff.trans H
  have atx (i : τ) : g (x i)=y i := (ident _ _).mp (inv _)
  refine ⟨{ toFun := g
            inj' := fun a b h=>(inv a).symm.trans (((ident _ _).mpr h).trans (inv b))
            map_fun' := fun {n} f=>isEmptyElim f
            map_rel' := ?_ },atx⟩
  intro n R u
  have H := eq (R.formula (fun i=>Term.var (pre (u i))))
  rw [Formula.realize_rel,Formula.realize_rel] at H
  change Structure.RelMap R (fun j=>(x (pre (u j))).val) ↔ Structure.RelMap R (g∘u) at H
  change Structure.RelMap R (g∘u) ↔ Structure.RelMap R (fun j=>(u j).val)
  simpa only [inv] using H.symm

variable [ (actionLanguage G).Structure M] [(actionLanguage G).Structure N]
variable [M ⊨ (actionLanguage G).completeTheory α] [N ⊨ (actionLanguage G).completeTheory α]

omit [Infinite α] [M ⊨ (actionLanguage G).completeTheory α] [N ⊨ (actionLanguage G).completeTheory α] in
private theorem orbit_atom_transfer_across_embedding (τ : Type*) [Fintype τ]
    (a : τ→α) (S : (actionLanguage G).Substructure M) (u : τ→S) (f : S↪[actionLanguage G]N) :
    (orbitAtom G a).Realize (f∘u) ↔ (orbitAtom G a).Realize (Subtype.val ∘u) := by
  let e := (Fintype.equivFin τ).symm
  simp only [orbitAtom,Formula.realize_rel,Term.realize_var]
  exact f.map_rel' _ (u∘e)

private theorem enumeration_elementary (oligo : ∀n,Finite (TupleOrbits G α n))
    (τ : Type*) [Fintype τ] (S : (actionLanguage G).Substructure M) (u : τ→S) (f : S↪[actionLanguage G]N) :
    ∀φ:(actionLanguage G).Formula τ,φ.Realize (Subtype.val∘u) ↔ φ.Realize (f∘u) := by
  obtain ⟨o,atO⟩ := canonical_model_tuple_type G oligo τ M (Subtype.val∘u)
  have base := (realize_orbitAtom G o.out o.out).mpr (MatchOrbit.refl ..)
  have H := (orbit_atom_transfer_across_embedding G τ o.out S u f).mpr ((atO _).mpr base)
  exact fun φ=>(atO φ).trans (canonical_orbit_atom_isolates G τ N o (f∘u) H φ).symm

/-- Each finite partial isomorphism extends over one more element of its source.
A single existential over the isolated orbit atom suffices; no saturation is assumed. -/
theorem canonical_extension_pair (oligo : ∀n,Finite (TupleOrbits G α n)) : (actionLanguage G).IsExtensionPair M N := by
  classical
  let L := actionLanguage G
  apply isExtensionPair_iff_exists_embedding_closure_singleton_sup.mpr
  intro S sFG f m
  let : Finite S := sFG.finite
  let : Fintype S := Fintype.ofFinite _
  let W : L.Substructure M := Substructure.closure L {m} ⊔ S
  let u : S⊕Unit→M := Sum.elim Subtype.val (fun _=>m)
  obtain ⟨o,same⟩ := canonical_model_tuple_type G oligo (S⊕Unit) M u
  let atom := orbitAtom G o.out
  let ψ := atom.iExs Unit
  have atomM : atom.Realize u := (same _).mpr ((realize_orbitAtom G _ _).mpr (MatchOrbit.refl ..))
  have existsM : ψ.Realize (Subtype.val:S→M) := Formula.realize_iExs.mpr ⟨fun _=>m,atomM⟩
  have existsN : ψ.Realize (f:S→N) := (enumeration_elementary G oligo S S id f ψ).mp existsM
  obtain ⟨r,rr⟩ := Formula.realize_iExs.mp existsN
  let y : S⊕Unit→N := Sum.elim f r
  have eqT (φ : L.Formula (S⊕Unit)) := (same φ).trans (canonical_orbit_atom_isolates G (S⊕Unit) N o y rr φ).symm
  let w (a : S⊕Unit) : W := ⟨u a,by cases a with
                                      | inl s=>exact (show S≤W from le_sup_right) s.property
                                      | inr _=>exact (show Substructure.closure L {m}≤W from le_sup_left) (Substructure.subset_closure (Set.mem_singleton m))⟩
  have on : Function.Surjective w := by
    intro z
    have eqw : (W:Set M)=insert m (S:Set M) := by
      calc (W:Set M) = (Substructure.closure L (insert m (S:Set M)):Set M) := by rw [Substructure.closure_insert,Substructure.closure_eq]
           _ = _ := Substructure.closure_eq_of_isRelational _ _
    have hz : z.val∈insert m (S:Set M) := eqw ▸ z.property
    rcases hz with h|h
    · exact ⟨.inr (),Subtype.ext h.symm⟩
    · exact ⟨.inl ⟨z.val,h⟩,rfl⟩
  obtain ⟨g,good⟩ := embedding_of_enumeration W w y on eqT
  refine ⟨g,Embedding.ext (fun s=>(good (.inl s)).symm)⟩

/-- Every pair of countably infinite canonical-theory models is actually isomorphic. -/
theorem canonical_countable_categoricity (oligo : ∀n,Finite (TupleOrbits G α n)) :
    (Cardinal.aleph0).Categorical ((actionLanguage G).completeTheory α) := by
  classical
  intro D E dcount ecount
  obtain ⟨_⟩ := Cardinal.denumerable_iff.mpr dcount
  obtain ⟨_⟩ := Cardinal.denumerable_iff.mpr ecount
  let L := actionLanguage G
  let S : L.Substructure D := Substructure.closure L ∅
  let : IsEmpty S := ⟨fun x=> ((Substructure.mem_closure_iff_of_isRelational L ∅ x.val).mp x.property).elim⟩
  let x : Empty→S := Empty.elim
  let y : Empty→E := Empty.elim
  have on : Function.Surjective x := fun z=>isEmptyElim z
  have eqT (φ : L.Formula Empty) : φ.Realize (Subtype.val∘x) ↔ φ.Realize y := by
    have h := (realize_iff_of_model_completeTheory α D φ).trans (realize_iff_of_model_completeTheory α E φ).symm
    change φ.Realize (Subtype.val∘x) ↔ φ.Realize y
    rw [show (Subtype.val∘x)=(default : Empty→D) from Subsingleton.elim _ _,
        show y=(default : Empty→E) from Subsingleton.elim _ _]
    exact h
  obtain ⟨f,_⟩ := embedding_of_enumeration S x y on eqT
  let seed : L.FGEquiv D E := ⟨⟨S,_,f.equivRange⟩,Substructure.fg_iff_finite.mpr inferInstance⟩
  obtain ⟨e,_⟩ := equiv_between_cg cg_of_countable cg_of_countable seed (canonical_extension_pair G oligo) (canonical_extension_pair G oligo)
  exact ⟨e⟩

#print axioms canonical_extension_pair
#print axioms canonical_countable_categoricity
end KiwiLean.R418
