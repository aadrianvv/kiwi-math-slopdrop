import KiwiLean.R418.QuantitativeComponent
import KiwiLean.R418.ComponentAction
import KiwiLean.R418.TupleSetComparison
import KiwiLean.R418.SingletonDichotomy
import Mathlib.Data.Rat.Denumerable

/-! Instantiate the component palettes with the *actual* finite-chain
quotient from §6, including isolated singleton classes. The harmless
extra colour at every arity contributes an entire exp(z) to the EGF,
so no positivity assumption on the possibly-zero lower rate is needed. -/
namespace KiwiLean.R418
open Filter Finset
open scoped NNReal ENNReal
variable {α : Type*} [Infinite α] {G : Subgroup (Equiv.Perm α)}

/-- The only BL-level facts used on actual rational-indexed sequences.
They refer to literal orbit indiscernibility, not a local count, an
assembly/convergence estimate, or a putative limiting rate. -/
structure AssemblySingletonInputs (G : Subgroup (Equiv.Perm α)) : Prop where
  oneCut : ∀ I : ℚ ↪ α, OrbitIndiscernibleOn G I Set.univ ∅ → OneCutProfiles G I
  trivial : ∀ I : ℚ ↪ α, OrbitIndiscernibleOn G I Set.univ ∅ → EndlessTrivial G I

private theorem rational_endless_cofinite (E : Finset ℚ) : Endless ((↑E : Set ℚ)ᶜ) := by
  have low (x : ℚ) : ∃j∈(↑E : Set ℚ)ᶜ,j<x := by
    obtain ⟨j,hj,hE⟩ := ((Set.Iio_infinite x).sdiff E.finite_toSet).nonempty
    exact ⟨j,hE,hj⟩
  have high (x : ℚ) : ∃j∈(↑E : Set ℚ)ᶜ,x<j := by
    obtain ⟨j,hj,hE⟩ := ((Set.Ioi_infinite x).sdiff E.finite_toSet).nonempty
    exact ⟨j,hE,hj⟩
  obtain ⟨j,hj,_⟩ := low 0
  exact ⟨⟨j,hj⟩,fun x _ => ⟨low x,high x⟩⟩

private def F (G : Subgroup (Equiv.Perm α)) : Set (ℚ ↪ α) :=
  {I | OrbitIndiscernibleOn G I Set.univ ∅ ∧ NotAnIndiscernibleSet G I}

omit [Infinite α] in
private theorem F_invariant (I : ℚ ↪ α) (hI : I∈F G) (g : Equiv.Perm α) (hg : g∈G) : I.trans g.toEmbedding ∈ F G := by
  have move {n : ℕ} (v : Fin n → α) : MatchOrbit G ∅ v (g ∘ v) := ⟨g,hg,by simp,fun _=>rfl⟩
  refine ⟨fun n p q hp hq => (move (I ∘ p)).symm.trans ((hI.1 n p q hp hq).trans (move (I ∘ q))),?_⟩
  obtain ⟨n,w,σ,bad⟩ := hI.2
  exact ⟨n,w,σ,fun good => bad ((move (I ∘ w)).trans (good.trans (move ((I ∘ w) ∘ σ)).symm))⟩

private noncomputable def genuineSeq (H : AssemblySingletonInputs G) (I : ℚ ↪ α) (h : I∈F G) : PatchSequence G I where
  ind := h.1
  notSet := by obtain ⟨n,w,σ,bad⟩ := h.2; exact ⟨n,w,fun _=>Set.mem_univ _,σ,bad⟩
  triviality := fun E D single=>H.trivial I h.1 _ (rational_endless_cofinite E) D single
  cut := fun x _=>(H.oneCut I h.1 x).choose

omit [Infinite α] in
private theorem no_patch_isolated (P : Set (Set α)) {x y : α} (none : ∀T∈P,x∉T)
    (h : Relation.ReflTransGen (CommonPatch P) x y) : y=x := by
  induction h with
  | refl => rfl
  | tail _ e ih => obtain ⟨T,ht,hz,_⟩ := e; exact False.elim (none T ht (ih ▸ hz))

/-- The estimate is uniform over every genuine quotient component, not
only those classes that happen to contain a patch root. -/
theorem genuine_tuple_colours (G : Subgroup (Equiv.Perm α)) (H : AssemblySingletonInputs G)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n))
    (finite : liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤) (c : GenuineComponents G ℚ) (m : ℕ) :
    ∃ col : PatchTuples {x | componentOf G ℚ x=c} m → Fin (tupleAllowance G α m+1), ∀ v w,
      col v=col w → ExteriorTupleTypeEq G {x | componentOf G ℚ x=c} v.val w.val := by
  classical
  let P := genuineSequencePatches G ℚ
  let C := {x | componentOf G ℚ x=c}
  have self : componentOf G ℚ c.out=c := c.out_eq
  have shape : C={x | Relation.ReflTransGen (CommonPatch P) c.out x} := by
    ext x; change componentOf G ℚ x=c ↔ Relation.ReflTransGen (CommonPatch P) c.out x
    constructor
    · intro hx; exact (componentOf_eq_iff G ℚ _ _).mp (self.trans hx.symm)
    · intro hx; exact ((componentOf_eq_iff G ℚ _ _).mpr hx).symm.trans self
  by_cases root : ∃I∈F G,c.out∈PersistentPatch G (I : ℚ→α)
  · obtain ⟨I,hi,root⟩ := root
    have comp : CompressesInto G P C := by
      rw [shape]
      exact compresses_from_singleton_inputs (F G) F_invariant (genuineSeq H) (fun J hj=>H.oneCut J hj.1)
        (fun J hj=>H.trivial J hj.1) (fun J _ K _=>finite_labelled_liminf_no_double_break G oligo finite J K) oligo finite hi root
    have patches (T : Set α) (hT : T∈P) : PatchBound G T m (tupleAllowance G α m) := by
      obtain ⟨J,hJ,rfl⟩ := hT
      exact quantified_tuple_palette J (genuineSeq H J hJ) oligo finite m
    obtain ⟨col,correct⟩ := labelled_component_palette comp m (tupleAllowance G α m) patches
    exact ⟨fun v=>(col v).castSucc,fun v w eq=>(correct v w).mp (Fin.castSucc_inj.mp eq)⟩
  · have no : ∀T∈P,c.out∉T := by
      rintro _ ⟨I,hI,rfl⟩ h
      exact root ⟨I,hI,h⟩
    have only (x : α) (hx : x∈C) : x=c.out := no_patch_isolated P no ((Set.ext_iff.mp shape x).mp hx)
    refine ⟨fun _=>0,?_⟩
    intro v w _ D _
    refine ⟨1,G.one_mem,by simp,?_⟩
    intro j
    exact (only _ (v.property j)).trans (only _ (w.property j)).symm

/-- Unordered types in each actual component, with exact equivalence in
both directions as required for intrinsic palette transport. Finite
unlabelled lower rate alone pays for the separate labelled singleton
obstruction through the true tuple-to-set orbit comparison. -/
theorem genuine_set_colours [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (H : AssemblySingletonInputs G)
    (oligo : ∀n,Finite (TupleOrbits G α n))
    (finite : liminf (rootRate (setOrbitSeq G α)) atTop≠⊤) (c : GenuineComponents G ℚ) (m : ℕ) :
    ∃ col : {s : Set.powersetCard α m // ∀x∈s.val,x∈({x | componentOf G ℚ x=c} : Set α)} → Fin (setAllowance G α m+1),
      ∀v w, col v=col w ↔ ExteriorSetTypeEq G {x | componentOf G ℚ x=c} v.val.val w.val.val := by
  classical
  let P := genuineSequencePatches G ℚ
  let C := {x | componentOf G ℚ x=c}
  have finiteL := ((labelled_liminf_le_unlabelled_liminf oligo).trans_lt (lt_top_iff_ne_top.mpr finite)).ne
  have setO (n) : Finite (SetOrbits G α n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    exact set_orbits_finite_of_tuple_orbits n
  have self : componentOf G ℚ c.out=c := c.out_eq
  have shape : C={x | Relation.ReflTransGen (CommonPatch P) c.out x} := by
    ext x; change componentOf G ℚ x=c ↔ Relation.ReflTransGen (CommonPatch P) c.out x
    constructor
    · intro hx; exact (componentOf_eq_iff G ℚ _ _).mp (self.trans hx.symm)
    · intro hx; exact ((componentOf_eq_iff G ℚ _ _).mpr hx).symm.trans self
  by_cases root : ∃I∈F G,c.out∈PersistentPatch G (I : ℚ→α)
  · obtain ⟨I,hi,root⟩ := root
    have comp : CompressesInto G P C := by
      rw [shape]
      exact compresses_from_singleton_inputs (F G) F_invariant (genuineSeq H) (fun J hj=>H.oneCut J hj.1)
        (fun J hj=>H.trivial J hj.1) (fun J _ K _=>finite_labelled_liminf_no_double_break G oligo finiteL J K) oligo finiteL hi root
    have patches (T : Set α) (hT : T∈P) : ConfigBound G (fun s : Set.powersetCard α m => s.val) T (setAllowance G α m) := by
      obtain ⟨J,hJ,rfl⟩ := hT
      exact quantified_set_palette J (genuineSeq H J hJ) setO finite m
    obtain ⟨col,correct⟩ := unlabelled_component_palette comp m (setAllowance G α m) patches
    exact ⟨fun v=>(col v).castSucc,fun v w=>(Fin.castSucc_inj).trans (correct v w)⟩
  · have no : ∀T∈P,c.out∉T := by
      rintro _ ⟨I,hI,rfl⟩ h
      exact root ⟨I,hI,h⟩
    have only (x : α) (hx : x∈C) : x=c.out := no_patch_isolated P no ((Set.ext_iff.mp shape x).mp hx)
    refine ⟨fun _=>0,?_⟩
    intro v w
    have same : v.val.val=w.val.val := by
      by_cases hm : m=0
      · exact (card_eq_zero.mp (v.val.property.trans hm)).trans (card_eq_zero.mp (w.val.property.trans hm)).symm
      · have uni (s : {s : Set.powersetCard α m // ∀x∈s.val,x∈C}) : s.val.val={c.out} := by
          apply subset_antisymm (fun x hx=>mem_singleton.mpr (only x (s.property x hx)))
          apply singleton_subset_iff.mpr
          obtain ⟨x,hx⟩ := card_pos.mp (show 0<s.val.val.card from by rw [show s.val.val.card=m from s.val.property]; exact Nat.pos_of_ne_zero hm)
          rwa [←only x (s.property x hx)]
        exact (uni v).trans (uni w).symm
    constructor
    · intro _ D _
      refine ⟨1,G.one_mem,by simp,?_⟩
      intro z
      simpa only [Equiv.Perm.one_apply,exists_prop,exists_eq_right] using (show z∈v.val.val ↔ z∈w.val.val by rw [same])
    · intro _; rfl

#print axioms genuine_set_colours
#print axioms genuine_tuple_colours
end KiwiLean.R418
