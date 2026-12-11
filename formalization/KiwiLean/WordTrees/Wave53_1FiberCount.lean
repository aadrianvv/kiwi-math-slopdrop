import KiwiLean.WordTrees.Wave53_1Similarity

namespace KiwiLean.Wave53_1
open scoped BigOperators Nat
variable {X : Type*} [DecidableEq X] [Fintype X]

noncomputable def equippedType (u : AllEquipped X) : Multiset ℕ :=
  cycleSizes (u.2 : u.1 → u.1)

omit [Fintype X] in
theorem equippedType_sum (u : AllEquipped X) : (equippedType u).sum=u.1.card := by
  rw [equippedType,cycleSizes_perm,u.2.partition.parts_sum,Fintype.card_coe]

omit [Fintype X] in
theorem perm_fibre (u : AllEquipped X) (S : Finset X) :
    (Finset.univ.filter fun σ : Equiv.Perm S => cycleSizes σ=equippedType u).card =
      if S.card=u.1.card then u.1.card ! / cycleWeight (equippedType u) else 0 := by
  classical
  by_cases he : S.card=u.1.card
  · rw [ite_eq_left he]
    let e := Finset.equivOfCardEq he.symm
    let σ := e.permCongr u.2
    have ht : cycleSizes σ=equippedType u := by
      exact (sizes_equiv e (f:=u.2) (g:=σ) (fun a => by simp [σ])).symm
    rw [←ht,cycles_type_multiplicity,Fintype.card_coe,he]
  · rw [ite_eq_right he]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro σ _ h
    have h' := congrArg Multiset.sum h
    rw [cycleSizes_perm,σ.partition.parts_sum,Fintype.card_coe,equippedType_sum] at h'
    exact he h'

noncomputable def equippedSupport (Y : Finset X) : Finset (AllEquipped X) :=
  (Finset.univ : Finset (AllEquipped X)).filter fun u => u.1⊆Y

noncomputable def equippedFibre (Y : Finset X) (l : Multiset ℕ) : Finset (AllEquipped X) :=
  (equippedSupport Y).filter fun u => equippedType u=l

theorem equippedFibre_card (Y : Finset X) (u : AllEquipped X) :
    (equippedFibre Y (equippedType u)).card =
      Y.card.choose u.1.card*(u.1.card ! / cycleWeight (equippedType u)) := by
  classical
  let s : Finset (AllEquipped X) :=
    (Y.powersetCard u.1.card).sigma
      (fun S => Finset.univ.filter fun σ : Equiv.Perm S => cycleSizes σ=equippedType u)
  have hEq : equippedFibre Y (equippedType u)=s := by
    ext v
    rw [equippedFibre,equippedSupport,Finset.mem_filter,Finset.mem_filter]
    simp only [s,Finset.mem_univ,true_and,Finset.mem_sigma,Finset.mem_powersetCard]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hs,he⟩
      refine ⟨⟨hs,?_⟩,he⟩
      exact (equippedType_sum v).symm.trans ((congrArg Multiset.sum he).trans (equippedType_sum u))
    · rintro ⟨⟨hss,_⟩,he⟩
      exact ⟨hss,he⟩
  rw [hEq,Finset.card_sigma]
  calc
    _ = ∑ _S∈Y.powersetCard u.1.card,(u.1.card ! / cycleWeight (equippedType u)) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [perm_fibre u S,ite_eq_left (Finset.mem_powersetCard.mp hS).2]
    _ = _ := by simp

#print axioms equippedFibre_card
end KiwiLean.Wave53_1
