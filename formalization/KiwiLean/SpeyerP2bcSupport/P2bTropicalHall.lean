module

public import KiwiLean.SpeyerP2bcSupport.P2bOptimalCut
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Finite E]

theorem match_two_levels_with_one_single (a b : E→ℝ) {C : Set E} {e : E}
    (hgen : LinearIndependent ℚ (fun i=>a i-b i)) (first : Bool) :
    ∃ (f : C→ℝ⊕ℝ), Function.Injective f ∧ ∀ i : C,
      (f i=Sum.inl (a i) ∧ (i.val≠e ∨ first=true)) ∨
      (f i=Sum.inr (b i) ∧ (i.val≠e ∨ first=false)) := by
  let L (i : C) : Finset (ℝ⊕ℝ) :=
    ({Sum.inl (a i), Sum.inr (b i)} : Finset (ℝ⊕ℝ)).filter (fun x=>
      (x=Sum.inl (a i) ∧ (i.val≠e ∨ first=true)) ∨ (x=Sum.inr (b i) ∧ (i.val≠e ∨ first=false)))
  have Ls (i : C) (x : ℝ⊕ℝ) : x∈L i ↔
      (x=Sum.inl (a i) ∧ (i.val≠e ∨ first=true)) ∨
      (x=Sum.inr (b i) ∧ (i.val≠e ∨ first=false)) := by
    simp only [L,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have H (F : Finset C) : F.card≤(F.biUnion L).card := by
    let T := Subtype.val '' (↑(F.filter fun i=>i.val≠e) : Set C)
    have ht : T.ncard=(F.filter fun i=>i.val≠e).card := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset]
    have hF : F.card≤T.ncard+1 := by
      have hh := Finset.card_filter_add_card_filter_not (s:=F) (fun i=>i.val≠e)
      have hd : (F.filter fun i=>¬i.val≠e).card≤1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        apply Subtype.ext
        exact (not_not.mp (Finset.mem_filter.mp hx).2).trans (not_not.mp (Finset.mem_filter.mp hy).2).symm
      omega
    by_cases hne : T.Nonempty
    · let V : Set (ℝ⊕ℝ) := (Sum.inl '' (a '' T)) ∪ (Sum.inr '' (b '' T))
      have dv : Disjoint (Sum.inl '' (a '' T) : Set (ℝ⊕ℝ)) (Sum.inr '' (b '' T)) := by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨x,_,rfl⟩ ⟨y,_,H⟩
        cases H
      have hv : V.ncard=(a '' T).ncard+(b '' T).ncard := by
        rw [Set.ncard_union_eq dv,Set.ncard_image_of_injective _ Sum.inl_injective,
          Set.ncard_image_of_injective _ Sum.inr_injective]
      have hVT : V⊆(↑(F.biUnion L) : Set (ℝ⊕ℝ)) := by
        rintro _ (⟨_,⟨_,⟨i,hi,rfl⟩,rfl⟩,rfl⟩ | ⟨_,⟨_,⟨i,hi,rfl⟩,rfl⟩,rfl⟩)
        · exact Finset.mem_biUnion.mpr ⟨i,(Finset.mem_filter.mp hi).1,(Ls _ _).mpr
            (Or.inl ⟨rfl,Or.inl (Finset.mem_filter.mp hi).2⟩)⟩
        · exact Finset.mem_biUnion.mpr ⟨i,(Finset.mem_filter.mp hi).1,(Ls _ _).mpr
            (Or.inr ⟨rfl,Or.inl (Finset.mem_filter.mp hi).2⟩)⟩
      have hcap := Set.ncard_le_ncard hVT (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset,hv] at hcap
      have hl := tropical_two_levels_card_bound a b hne (hgen.comp Subtype.val
        (Subtype.val_injective : Function.Injective (Subtype.val : T→E)))
      simp only [zCard_ncard] at hl
      omega
    · have hT : T.ncard=0 := by rw [not_nonempty_iff_eq_empty.mp hne,Set.ncard_empty]
      by_cases hF' : F.Nonempty
      · obtain ⟨i,hi⟩ := hF'
        have hv : (F.biUnion L).Nonempty := by
          cases h : first
          · exact ⟨Sum.inr (b i),Finset.mem_biUnion.mpr ⟨i,hi,(Ls _ _).mpr (Or.inr ⟨rfl,Or.inr h⟩)⟩⟩
          · exact ⟨Sum.inl (a i),Finset.mem_biUnion.mpr ⟨i,hi,(Ls _ _).mpr (Or.inl ⟨rfl,Or.inr h⟩)⟩⟩
        have hp := Finset.card_pos.mpr hv
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hF']
  obtain ⟨f,hf,hs⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp H
  exact ⟨f,hf,fun i=>(Ls _ _).mp (hs i)⟩

#print axioms match_two_levels_with_one_single
end KiwiLean.Speyer.Structure.Penultimate
