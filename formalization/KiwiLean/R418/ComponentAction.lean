import KiwiLean.R418.OwnPersistentPatch
import KiwiLean.R418.ActualOrbitExtension

/-! The quotient in §6 is literal: vertices are identified iff linked
by a finite chain of genuine persistent patches, and every ambient
automorphism induces an actual permutation of these components. -/
namespace KiwiLean.R418
variable {α ι : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

/-- Finite chains, including the empty chain at an isolated vertex. -/
def patchComponentSetoid (P : Set (Set α)) : Setoid α where
  r := Relation.ReflTransGen (CommonPatch P)
  iseqv := by
    refine ⟨fun _ => .refl,?_,fun h k => h.trans k⟩
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ e ih => obtain ⟨T,ht,hx,hy⟩ := e; exact ih.head ⟨T,ht,hy,hx⟩

abbrev GenuineComponents (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι] :=
  Quotient (patchComponentSetoid (genuineSequencePatches G ι))

def componentOf (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι] (x : α) : GenuineComponents G ι := Quotient.mk _ x

theorem componentOf_eq_iff (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι] (x y : α) :
    componentOf G ι x=componentOf G ι y ↔ Relation.ReflTransGen (CommonPatch (genuineSequencePatches G ι)) x y := Quotient.eq

private theorem genuine_patches_image {T : Set α} (h : T∈genuineSequencePatches G ι) (g : G) :
    g.val '' T ∈ genuineSequencePatches G ι := by
  obtain ⟨I,⟨ind,nt⟩,rfl⟩ := h
  have move {n : ℕ} (v : Fin n → α) : MatchOrbit G ∅ v (g.val ∘ v) := ⟨g.val,g.property,by simp,fun _=>rfl⟩
  refine ⟨I.trans g.val.toEmbedding,⟨?_,?_⟩,(persistent_image I g.val g.property).symm⟩
  · intro n p q hp hq
    exact (move (I ∘ p)).symm.trans ((ind n p q hp hq).trans (move (I ∘ q)))
  · obtain ⟨n,w,σ,bad⟩ := nt
    exact ⟨n,w,σ,fun good => bad ((move (I ∘ w)).trans (good.trans (move ((I ∘ w) ∘ σ)).symm))⟩

private theorem genuine_reach_image (g : G) {x y : α}
    (h : Relation.ReflTransGen (CommonPatch (genuineSequencePatches G ι)) x y) :
    Relation.ReflTransGen (CommonPatch (genuineSequencePatches G ι)) (g.val x) (g.val y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨T,ht,hx,hy⟩ := e
    exact ih.tail ⟨g.val '' T,genuine_patches_image ht g,⟨_,hx,rfl⟩,⟨_,hy,rfl⟩⟩

def componentPermutation (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι] (g : G) :
    Equiv.Perm (GenuineComponents G ι) where
  toFun := Quotient.map g.val (fun _ _ h => genuine_reach_image g h)
  invFun := Quotient.map g.val.symm (fun _ _ h => genuine_reach_image g⁻¹ h)
  left_inv := fun q => Quotient.inductionOn q (fun x => congrArg (componentOf G ι) (g.val.symm_apply_apply x))
  right_inv := fun q => Quotient.inductionOn q (fun x => congrArg (componentOf G ι) (g.val.apply_symm_apply x))

@[simp] theorem componentPermutation_mk (g : G) (x : α) :
    componentPermutation G ι g (componentOf G ι x)=componentOf G ι (g.val x) := rfl

def componentAction (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι] : G →* Equiv.Perm (GenuineComponents G ι) where
  toFun := componentPermutation G ι
  map_one' := Equiv.ext (fun q => Quotient.inductionOn q (fun _=>rfl))
  map_mul' := fun _ _ => Equiv.ext (fun q => Quotient.inductionOn q (fun _=>rfl))

/-- Using *any* supergroup of the image covers its permutation-group
topological closure. Section choices need not be equivariant. -/
theorem component_tuple_orbits_embed (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι]
    (Q : Subgroup (Equiv.Perm (GenuineComponents G ι))) (contains : (componentAction G ι).range≤Q) (n : ℕ) :
    Nonempty (TupleOrbits Q (GenuineComponents G ι) n ↪ TupleOrbits G α n) := by
  classical
  let sel : GenuineComponents G ι ↪ α := ⟨Quotient.out,fun x y h => x.out_eq.symm.trans ((congrArg (componentOf G ι) h).trans y.out_eq)⟩
  let key (o : TupleOrbits Q (GenuineComponents G ι) n) : TupleOrbits G α n := Quotient.mk _ (o.out.trans sel)
  refine ⟨⟨key,?_⟩⟩
  intro x y eq
  have same : Quotient.mk (MulAction.orbitRel G (Fin n ↪ α)) (x.out.trans sel) = Quotient.mk _ (y.out.trans sel) := eq
  obtain ⟨g,hg⟩ := Quotient.exact same
  let h : Q := ⟨componentPermutation G ι g,contains ⟨g,rfl⟩⟩
  have he : h • y.out=x.out := by
    ext j
    have H := congrArg (componentOf G ι) (DFunLike.congr_fun hg j)
    calc h.val (y.out j) = componentPermutation G ι g (componentOf G ι (y.out j).out) := congrArg h.val (y.out j).out_eq.symm
         _ = componentOf G ι (sel (x.out j)) := H
         _ = x.out j := (x.out j).out_eq
  calc x = Quotient.mk _ x.out := x.out_eq.symm
       _ = Quotient.mk _ y.out := Quotient.sound ⟨h,he⟩
       _ = y := y.out_eq

theorem component_orbit_count_le (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι]
    (Q : Subgroup (Equiv.Perm (GenuineComponents G ι))) (contains : (componentAction G ι).range≤Q) (n : ℕ)
    [Finite (TupleOrbits G α n)] : Nat.card (TupleOrbits Q (GenuineComponents G ι) n)≤Nat.card (TupleOrbits G α n) :=
  Nat.card_le_card_of_injective _ (component_tuple_orbits_embed G ι Q contains n).some.injective

#print axioms componentAction
#print axioms component_orbit_count_le
end KiwiLean.R418
