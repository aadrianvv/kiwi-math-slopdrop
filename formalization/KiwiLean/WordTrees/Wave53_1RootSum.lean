import KiwiLean.WordTrees.Wave53_1Root
import KiwiLean.WordTrees.Wave53_1PartitionCount

namespace KiwiLean.Wave53_1
open scoped BigOperators
open Function
variable {X : Type*} [DecidableEq X] [Fintype X]

abbrev AllEquipped (X : Type*) [DecidableEq X] := Σ S : Finset X, Equiv.Perm S

abbrev Matches (F : X → X) (u : AllEquipped X) : Prop :=
  ∀ v : u.1,F v.val=(u.2 v).val

noncomputable def selectEquippedEquiv (F : X → X) :
    EquippedSubset F ≃ {u : AllEquipped X // Matches F u} where
  toFun x := ⟨⟨x.1,x.2.val⟩,x.2.property⟩
  invFun u := ⟨u.val.1,⟨u.val.2,u.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq X] [Fintype X] in
theorem sole_periodic_fixed {F : X → X} {x : X} (h : periodicPts F={x}) : F x=x := by
  have hp : x∈periodicPts F := by rw [h]; exact rfl
  obtain ⟨d,hd,hD⟩ := hp
  have hQ : F x∈periodicPts F := ⟨d,hd,hD.apply_iterate 1⟩
  rw [h] at hQ
  exact hQ

noncomputable def signWeight (u : AllEquipped X) : ℤ :=
  (-1:ℤ)^(cycleSizes (u.2 : u.1 → u.1)).card

theorem root_sum_all (F : X → X) (x : X) :
    (if periodicPts F={x} then (1:ℤ) else 0) =
      ∑ u : AllEquipped X,
        if F x=x ∧ x∉u.1 ∧ Matches F u then signWeight u else 0 := by
  classical
  by_cases h : F x=x
  · have e := root_equipped_sum F h
    let _ : Fintype (EquippedSubset F) := Fintype.ofFinite _
    rw [e]
    simp only [h,true_and,←Finset.sum_filter]
    let p : EquippedSubset F → Prop := fun u => x∉u.1
    let q : AllEquipped X → Prop := fun u => x∉u.1 ∧ Matches F u
    change (∑ a∈Finset.univ.filter p,(-1:ℤ)^(cycleSizes (a.2.val : a.1 → a.1)).card)=
      ∑ u∈Finset.univ.filter q,signWeight u
    let f := selectEquippedEquiv F
    refine Finset.sum_bij (fun a _ => (f a).val) ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2,(f a).property⟩
    · intro a _ b _ hab
      exact f.injective (Subtype.ext hab)
    · intro u hu
      obtain ⟨hᵤ,hM⟩ := (Finset.mem_filter.mp hu).2
      let z : {u : AllEquipped X // Matches F u} := ⟨u,hM⟩
      have he : (f (f.symm z)).val=u := congrArg Subtype.val (f.apply_symm_apply z)
      exact ⟨f.symm z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hᵤ⟩,he⟩
    · intro a _
      rfl
  · rw [ite_eq_right (fun h' => h (sole_periodic_fixed h'))]
    simp [h]

/-- The rooted count is now entirely in terms of finite anchor permutations.
No map is tested for the desired unique-periodic-point property on the right. -/
theorem rooted_count_endpoint (w : List Bool) (x : X) :
    ((Finset.univ.filter fun B : Automaton X => periodicPts (follow B w)={x}).card : ℤ) =
    ∑ u : AllEquipped X, signWeight u *
      ((Finset.univ.filter fun B : Automaton X => follow B w x=x ∧ x∉u.1 ∧ Matches (follow B w) u).card : ℤ) := by
  classical
  have sumCard (s : Finset (Automaton X)) : (s.card : ℤ) = ∑ _B∈s, (1:ℤ) := by simp
  rw [sumCard,Finset.sum_filter]
  simp_rw [root_sum_all (follow _ _) x]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [sumCard,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  by_cases h : follow B w x=x ∧ x∉u.1 ∧ Matches (follow B w) u <;> simp [h]

#print axioms rooted_count_endpoint
end KiwiLean.Wave53_1
