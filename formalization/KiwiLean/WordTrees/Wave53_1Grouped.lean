import KiwiLean.WordTrees.Wave53_1FiberCount

namespace KiwiLean.Wave53_1
open scoped BigOperators Nat
variable {X : Type*} [DecidableEq X] [Fintype X]

noncomputable def eligibleTypes (Y : Finset X) : Finset (Multiset ℕ) :=
  (equippedSupport Y).image equippedType

noncomputable def typeRep (Y : Finset X) {l : Multiset ℕ} (h : l∈eligibleTypes Y) :
    AllEquipped X := Classical.choose (Finset.mem_image.mp h)

theorem typeRep_properties (Y : Finset X) {l : Multiset ℕ} (h : l∈eligibleTypes Y) :
    (typeRep Y h).1⊆Y ∧ equippedType (typeRep Y h)=l := by
  have e := Classical.choose_spec (Finset.mem_image.mp h)
  exact ⟨(Finset.mem_filter.mp e.1).2,e.2⟩

theorem grouped_sum {R : Type*} [Semiring R] (Y : Finset X) (f : AllEquipped X → R)
    (constant : ∀ u, u.1⊆Y → ∀ v, v.1⊆Y → equippedType u=equippedType v → f u=f v) :
    (∑ u∈equippedSupport Y,f u)=
      ∑ l∈(eligibleTypes Y).attach,
        ((Y.card.choose l.val.sum*(l.val.sum ! / cycleWeight l.val)) : ℕ) * f (typeRep Y l.property) := by
  classical
  have hh : ∀ u∈equippedSupport Y,equippedType u∈eligibleTypes Y := fun _ h =>
    Finset.mem_image.mpr ⟨_,h,rfl⟩
  rw [←Finset.sum_fiberwise_of_maps_to hh f,←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro l _
  let u := typeRep Y l.property
  have hu := typeRep_properties Y l.property
  have e (v : AllEquipped X) (hv : v∈equippedFibre Y l.val) : f v=f u := by
    obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hv
    exact constant v (Finset.mem_filter.mp hs).2 u hu.1 (ht.trans hu.2.symm)
  have hF : (equippedFibre Y l.val).card =
      Y.card.choose l.val.sum*(l.val.sum ! / cycleWeight l.val) := by
    have he := equippedFibre_card Y u
    rwa [←equippedType_sum u,hu.2] at he
  change (∑ v∈equippedFibre Y l.val,f v)=_
  rw [Finset.sum_congr rfl e,Finset.sum_const,nsmul_eq_mul,hF]

theorem root_grouped_formula (w : List Bool) (x : X) :
    treeCount (X:=X) w=(Fintype.card X : ℤ)*
      ∑ l∈(eligibleTypes ((Finset.univ : Finset X).erase x)).attach,
        ((Fintype.card X-1).choose l.val.sum*(l.val.sum ! / cycleWeight l.val) : ℕ) *
        ((-1:ℤ)^l.val.card * (rootEndpointCount w x
          (typeRep ((Finset.univ : Finset X).erase x) l.property) : ℤ)) := by
  classical
  let Y := (Finset.univ : Finset X).erase x
  let f := fun u : AllEquipped X => signWeight u*(rootEndpointCount w x u : ℤ)
  have hyc : Y.card=Fintype.card X-1 := by simp [Y,Finset.card_erase_of_mem]
  have e : ∑ u ∈ equippedSupport Y,f u = ∑ u,f u := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hu
    have hu' : x∈u.1 := by
      by_contra hx
      apply hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun y hy => Finset.mem_erase.mpr
        ⟨fun he => hx (he ▸ hy),Finset.mem_univ _⟩⟩
    simp [f, rootEndpointCount,hu']
  rw [wordTree_partition_formula w x]
  change _ * (∑ u,f u) = _
  rw [←e,grouped_sum Y f ?_]
  · congr 1
    apply Finset.sum_congr rfl
    intro l _
    have hu := typeRep_properties Y l.property
    change (↑(Y.card.choose l.val.sum*(l.val.sum ! / cycleWeight l.val)) : ℤ) *
      ((-1:ℤ)^(equippedType (typeRep Y l.property)).card *
        (rootEndpointCount w x (typeRep Y l.property) : ℤ))=_
    rw [hyc,hu.2]
  · intro u hu v hv he
    have hu' : x∉u.1 := fun h => (Finset.mem_erase.mp (hu h)).1 rfl
    have hv' : x∉v.1 := fun h => (Finset.mem_erase.mp (hv h)).1 rfl
    change (-1:ℤ)^(equippedType u).card * (rootEndpointCount w x u : ℤ) =
      (-1:ℤ)^(equippedType v).card * (rootEndpointCount w x v : ℤ)
    rw [he,rootedTerm_same_type w x hu' hv' he]

omit [Fintype X] in
theorem jointWeight_type {R : Type*} [CommSemiring R] (z : ℕ → R) (u : AllEquipped X) :
    jointWeight z u=(equippedType u).toFinset.prod (fun k => z k^(equippedType u).count k) := by
  classical
  rw [jointWeight,Finset.prod_eq_multiset_prod,←Finset.prod_multiset_map_count]
  change (Multiset.map (z ∘ Finset.card) (cycles (u.2 : u.1 → u.1)).val).prod =
    ((equippedType u).map z).prod
  rw [equippedType,cycleSizes,Multiset.map_map]

theorem joint_grouped_formula {R : Type*} [CommSemiring R] (w : List Bool) (z : ℕ → R) :
    (∑ B : Automaton X, ∏ D∈cycles (follow B w),(1+z D.card)) =
      ∑ l∈(eligibleTypes (Finset.univ : Finset X)).attach,
        ((Fintype.card X).choose l.val.sum*(l.val.sum ! / cycleWeight l.val) : ℕ) *
        ((∏ k∈l.val.toFinset,z k^l.val.count k) *
          (partitionTerms
            (Function.Embedding.subtype (·∈(typeRep Finset.univ l.property).1))
            (typeRep Finset.univ l.property).2 w : R)) := by
  classical
  let f := fun u : AllEquipped X => jointWeight z u *
    (partitionTerms (Function.Embedding.subtype (·∈u.1)) u.2 w : R)
  have e : equippedSupport (Finset.univ : Finset X)=Finset.univ := by
    ext u
    simp [equippedSupport]
  rw [joint_partition_formula w z]
  change (∑ u,f u)=_
  rw [←e,grouped_sum Finset.univ f ?_]
  · apply Finset.sum_congr rfl
    intro l _
    let u := typeRep (Finset.univ : Finset X) l.property
    have h := (typeRep_properties (Finset.univ : Finset X) l.property).2
    change (↑((Finset.univ : Finset X).card.choose l.val.sum*(l.val.sum ! / cycleWeight l.val)) : R) *
      (jointWeight z u * (partitionTerms (Function.Embedding.subtype (·∈u.1)) u.2 w : R))=_
    rw [jointWeight_type z u,h,Finset.card_univ]
  · intro u _ v _ he
    change jointWeight z u * (partitionTerms (Function.Embedding.subtype (·∈u.1)) u.2 w : R)=
      jointWeight z v * (partitionTerms (Function.Embedding.subtype (·∈v.1)) v.2 w : R)
    rw [jointWeight_type z u,jointWeight_type z v,he,jointTerm_same_type w he]


theorem eligibleTypes_exact (Y : Finset X) (l : Multiset ℕ) :
    l∈eligibleTypes Y ↔ l.sum≤Y.card ∧ ∀ k∈l,0<k := by
  classical
  constructor
  · intro h
    have hu := typeRep_properties Y h
    let u := typeRep Y h
    have hc : l.sum=u.1.card := hu.2 ▸ equippedType_sum u
    refine ⟨hc ▸ Finset.card_le_card hu.1,?_⟩
    intro k hk
    have hk' : k∈u.2.partition.parts := by
      rw [←cycleSizes_perm]
      change k∈equippedType u
      rwa [hu.2]
    exact u.2.partition.parts_pos hk'
  · rintro ⟨hN,hpos⟩
    obtain ⟨S,hSY,hS⟩ := Finset.exists_subset_card_eq hN
    let m := l.filter (fun k => 2≤k)
    let ones := l.filter (fun k => ¬2≤k)
    have hsplit : m+ones=l := Multiset.filter_add_not _ _
    have hon : ones=Multiset.replicate ones.card 1 := by
      apply Multiset.eq_replicate_of_mem
      intro k hk
      obtain ⟨h₁,h₂⟩ := Multiset.mem_filter.mp hk
      have h₃ := hpos k h₁
      omega
    have hm : ∀ k∈m,2≤k := fun _ hk => (Multiset.mem_filter.mp hk).2
    have hc : Fintype.card S=m.sum+ones.card := by
      have h := congrArg Multiset.sum hsplit
      have q : ones.sum=ones.card := by conv_lhs => rw [hon]; simp
      rw [Multiset.sum_add,q] at h
      rw [Fintype.card_coe,hS,←h]
    obtain ⟨σ,hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff S).mpr ⟨by omega,hm⟩
    have ht : equippedType (⟨S,σ⟩ : AllEquipped X)=l := by
      change cycleSizes σ=l
      have hsc : σ.support.card=m.sum := σ.sum_cycleType.symm.trans (congrArg Multiset.sum hσ)
      rw [cycleSizes_perm,Equiv.Perm.parts_partition,hσ,hc,hsc,Nat.add_sub_cancel_left,←hon,hsplit]
    exact Finset.mem_image.mpr ⟨⟨S,σ⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSY⟩,ht⟩

#print axioms root_grouped_formula
#print axioms joint_grouped_formula
#print axioms eligibleTypes_exact
end KiwiLean.Wave53_1
