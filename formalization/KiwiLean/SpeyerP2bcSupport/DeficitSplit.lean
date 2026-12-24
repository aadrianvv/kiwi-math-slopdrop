module

public import KiwiLean.SpeyerP2bcSupport.TopDeficit

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical
variable {E : Type*} [Finite E]

theorem rankDeficit_split (M : Matroid E) {A B X : Set E}
    (h : RankSplit (zRank M) M.E A B) (hX : X⊆M.E) :
    rankDeficit M X = rankDeficit (M ↾ A) (X∩A) + rankDeficit (M ↾ B) (X∩B) := by
  have E : (X∩A)∪(X∩B)=X := by
    rw [←inter_union_distrib_left,h.2.2.2.1,inter_eq_left.mpr hX]
  have h0 : zRank M ∅=0 := by simp [zRank]
  have R := rank_split_additive h0 (zRank_submod M) h.2.2.1
    (by rw [h.2.2.2.1]; exact h.2.2.2.2) (inter_subset_right : X∩A⊆A) (inter_subset_right : X∩B⊆B)
  rw [E] at R
  have D := zCard_union (h.2.2.1.mono (inter_subset_right : X∩A⊆A) (inter_subset_right : X∩B⊆B))
  rw [E] at D
  unfold rankDeficit
  have rwA : zRank (M ↾ A) (X∩A) = zRank M (X∩A) := by unfold zRank; rw [M.restrict_eRk_eq inter_subset_right]
  have rwB : zRank (M ↾ B) (X∩B) = zRank M (X∩B) := by unfold zRank; rw [M.restrict_eRk_eq inter_subset_right]
  rw [rwA,rwB,R,D]
  ring

theorem strict_deficit_minimum_join (M : Matroid E) {A B : Set E}
    (h : RankSplit (zRank M) M.E A B)
    (hA : ∀ X ⊂ A, rankDeficit (M ↾ A) A < rankDeficit (M ↾ A) X)
    (hB : ∀ X ⊂ B, rankDeficit (M ↾ B) B < rankDeficit (M ↾ B) X) :
    ∀ X ⊂ M.E, rankDeficit M M.E < rankDeficit M X := by
  intro X hx
  have hAS : A⊆M.E := h.2.2.2.1 ▸ subset_union_left
  have hBS : B⊆M.E := h.2.2.2.1 ▸ subset_union_right
  have g := rankDeficit_split M h (show M.E⊆M.E from Subset.rfl)
  rw [inter_eq_right.mpr hAS,inter_eq_right.mpr hBS] at g
  have f := rankDeficit_split M h hx.subset
  rw [g,f]
  by_cases a : X∩A=A
  · have b : X∩B ≠ B := by
      intro b
      have K : X = (X∩A)∪(X∩B) := by rw [←inter_union_distrib_left,h.2.2.2.1,inter_eq_left.mpr hx.subset]
      rw [a,b,h.2.2.2.1] at K
      exact hx.ne K
    rw [a]
    exact add_lt_add_right (hB _ (inter_subset_right.ssubset_of_ne b)) _
  · have A := hA _ (inter_subset_right.ssubset_of_ne a)
    by_cases b : X∩B=B
    · rw [b]
      exact add_lt_add_left A _
    · exact add_lt_add A (hB _ (inter_subset_right.ssubset_of_ne b))

#print axioms strict_deficit_minimum_join
end KiwiLean.Speyer.Structure.Penultimate
