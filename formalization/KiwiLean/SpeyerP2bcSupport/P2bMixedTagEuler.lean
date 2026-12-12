module

public import KiwiLean.SpeyerP2bcSupport.P2bEulerTags

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped Classical Topology BigOperators
variable {n : ℕ}

theorem mixed_tag_euler_inclusion_exclusion {I U : Type*} [Fintype I] [DecidableEq U]
    (tag : I→Finset U) (c : I→ℚ) (F G : Finset U) :
    (∑ i, (if F⊆tag i ∧ Disjoint G (tag i) then (1:ℚ) else 0)*c i)
      = ∑ H∈G.powerset,(-1:ℚ)^H.card *
          (∑ i,(if F∪H⊆tag i then (1:ℚ) else 0)*c i) := by
  calc
    _ = ∑ i,(if Disjoint G (tag i) then (1:ℚ) else 0)*((if F⊆tag i then (1:ℚ) else 0)*c i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : Disjoint G (tag i) <;> by_cases k : F⊆tag i <;> simp [h,k]
    _ = _ := by
      have J := euler_tag_avoidance tag (fun i=>(if F⊆tag i then (1:ℚ) else 0)*c i) G
      refine Eq.trans ?_ (J.trans ?_)
      · apply Finset.sum_congr rfl
        intro i _
        by_cases h : Disjoint G (tag i) <;> simp [h]
      apply Finset.sum_congr rfl
      intro H _
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : H⊆tag i <;> by_cases k : F⊆tag i <;> simp [Finset.union_subset_iff,h,k]

end KiwiLean.Speyer.Structure.Cells
