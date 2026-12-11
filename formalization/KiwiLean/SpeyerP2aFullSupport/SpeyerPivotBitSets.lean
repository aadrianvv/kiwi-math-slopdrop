module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotSets
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotTorus
public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualG

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set
open scoped Classical
variable {m n : ℕ}

theorem pivotLeft_char (p : Fin (m+1)) (r : Fin (m+n+1)) (T : Fin (m+n+1) → ℝˣ) :
    pivotTorusLeft p r T = T ∘ pivotIndexLeft p r := by
  funext i
  rcases eq_or_ne i p with rfl | hi
  · simp [pivotTorusLeft]
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    simp [pivotTorusLeft]

theorem pivotRight_char (q : Fin (n+1)) (r : Fin (m+n+1)) (T : Fin (m+n+1) → ℝˣ) :
    pivotTorusRight q r T = T ∘ pivotIndexRight q r := by
  funext i
  rcases eq_or_ne i q with rfl | hi
  · simp [pivotTorusRight]
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    simp [pivotTorusRight]

theorem pivotIndexLeft_inj (p : Fin (m+1)) (r : Fin (m+n+1)) :
    Function.Injective (pivotIndexLeft p r) := by
  let T := standardCharacters (m+n+1)
  have H := pivotTorusLeft_inj p r T (standardCharacters_injective _)
  rw [pivotLeft_char] at H
  exact fun _ _ h => H (congrArg T h)

theorem pivotIndexRight_inj (q : Fin (n+1)) (r : Fin (m+n+1)) :
    Function.Injective (pivotIndexRight q r) := by
  let T := standardCharacters (m+n+1)
  have H := pivotTorusRight_inj q r T (standardCharacters_injective _)
  rw [pivotRight_char] at H
  exact fun _ _ h => H (congrArg T h)

theorem pivot_off_left_not_right (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1)) (i : Fin m) :
    r.succAbove (finSumFinEquiv (.inl i)) ∉ Set.range (pivotIndexRight q r) := by
  intro H
  have K : r.succAbove (finSumFinEquiv (.inl i)) ∈
      Set.range (pivotIndexLeft p r) ∩ Set.range (pivotIndexRight q r) :=
    ⟨⟨p.succAbove i,pivotIndexLeft_off p r i⟩,H⟩
  rw [pivot_index_range_inter] at K
  exact (Fin.succAbove_ne _ _) K

theorem pivot_off_right_not_left (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1)) (i : Fin n) :
    r.succAbove (finSumFinEquiv (.inr i)) ∉ Set.range (pivotIndexLeft p r) := by
  intro H
  have K : r.succAbove (finSumFinEquiv (.inr i)) ∈
      Set.range (pivotIndexLeft p r) ∩ Set.range (pivotIndexRight q r) :=
    ⟨H,⟨q.succAbove i,pivotIndexRight_off q r i⟩⟩
  rw [pivot_index_range_inter] at K
  exact (Fin.succAbove_ne _ _) K

theorem pivot_series_bits (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (B : Set (Fin (m+1))) (C : Set (Fin (n+1))) (h : ¬(p∈B ∧ q∈C)) :
    bitVec (pivotIndexLeft p r '' B ∪ pivotIndexRight q r '' C) = mergedBits p q r 0 B C := by
  funext i
  rcases eq_or_ne i r with H | H
  · subst i
    have le : r∈pivotIndexLeft p r '' B ↔ p∈B := by
      have K : pivotIndexLeft p r p ∈ pivotIndexLeft p r '' B ↔ p∈B :=
        (pivotIndexLeft_inj p r).mem_set_image
      simpa only [pivotIndexLeft_at] using K
    have re : r∈pivotIndexRight q r '' C ↔ q∈C := by
      have K : pivotIndexRight q r q ∈ pivotIndexRight q r '' C ↔ q∈C :=
        (pivotIndexRight_inj q r).mem_set_image
      simpa only [pivotIndexRight_at] using K
    simp only [mergedBits,Fin.insertNth_apply_same,sub_zero,bitVec,mem_union,le,re]
    by_cases hB : p∈B <;> by_cases hC : q∈C <;> simp_all
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq H
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)).surjective i
    simp only [mergedBits,Fin.insertNth_apply_succAbove,Equiv.symm_apply_apply]
    cases j with
    | inl a =>
      have le : r.succAbove (finSumFinEquiv (.inl a))∈pivotIndexLeft p r '' B ↔ p.succAbove a∈B := by
        rw [←pivotIndexLeft_off p r a]
        exact (pivotIndexLeft_inj p r).mem_set_image
      have re : r.succAbove (finSumFinEquiv (.inl a)) ∉ pivotIndexRight q r '' C :=
        fun z => pivot_off_left_not_right p q r a (image_subset_range _ _ z)
      simp only [bitVec,mem_union,le,re,or_false,Sum.elim_inl]
    | inr b =>
      have re : r.succAbove (finSumFinEquiv (.inr b))∈pivotIndexRight q r '' C ↔ q.succAbove b∈C := by
        rw [←pivotIndexRight_off q r b]
        exact (pivotIndexRight_inj q r).mem_set_image
      have le : r.succAbove (finSumFinEquiv (.inr b)) ∉ pivotIndexLeft p r '' B :=
        fun z => pivot_off_right_not_left p q r b (image_subset_range _ _ z)
      simp only [bitVec,mem_union,le,re,false_or,Sum.elim_inr]

#print axioms pivot_series_bits

theorem pivot_parallel_bits (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (B : Set (Fin (m+1))) (C : Set (Fin (n+1))) (h : p∈B ∨ q∈C) :
    bitVec (parallelMerge r (pivotIndexLeft p r '' B) (pivotIndexRight q r '' C)) =
    mergedBits p q r 1 B C := by
  funext i
  rcases eq_or_ne i r with H | H
  · subst i
    have le : r∈pivotIndexLeft p r '' B ↔ p∈B := by
      have K : pivotIndexLeft p r p ∈ pivotIndexLeft p r '' B ↔ p∈B :=
        (pivotIndexLeft_inj p r).mem_set_image
      simpa only [pivotIndexLeft_at] using K
    have re : r∈pivotIndexRight q r '' C ↔ q∈C := by
      have K : pivotIndexRight q r q ∈ pivotIndexRight q r '' C ↔ q∈C :=
        (pivotIndexRight_inj q r).mem_set_image
      simpa only [pivotIndexRight_at] using K
    simp only [parallelMerge,mergedBits,Fin.insertNth_apply_same,bitVec,mem_union,mem_inter_iff,
      mem_sdiff,mem_singleton_iff,not_true_eq_false,and_false,false_or,le,re]
    by_cases hB : p∈B <;> by_cases hC : q∈C <;> simp [hB,hC] at h ⊢
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq H
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)).surjective i
    simp only [mergedBits,Fin.insertNth_apply_succAbove,Equiv.symm_apply_apply]
    cases j with
    | inl a =>
      have le : r.succAbove (finSumFinEquiv (.inl a))∈pivotIndexLeft p r '' B ↔ p.succAbove a∈B := by
        rw [←pivotIndexLeft_off p r a]
        exact (pivotIndexLeft_inj p r).mem_set_image
      have re : r.succAbove (finSumFinEquiv (.inl a)) ∉ pivotIndexRight q r '' C :=
        fun z => pivot_off_left_not_right p q r a (image_subset_range _ _ z)
      simp only [bitVec,parallelMerge,mem_union,mem_inter_iff,mem_sdiff,mem_singleton_iff,
        le,re,or_false,and_false,not_false_eq_true,and_true,H,Sum.elim_inl]
    | inr b =>
      have re : r.succAbove (finSumFinEquiv (.inr b))∈pivotIndexRight q r '' C ↔ q.succAbove b∈C := by
        rw [←pivotIndexRight_off q r b]
        exact (pivotIndexRight_inj q r).mem_set_image
      have le : r.succAbove (finSumFinEquiv (.inr b)) ∉ pivotIndexLeft p r '' B :=
        fun z => pivot_off_right_not_left p q r b (image_subset_range _ _ z)
      simp only [bitVec,parallelMerge,mem_union,mem_inter_iff,mem_sdiff,mem_singleton_iff,
        le,re,false_or,or_false,false_and,not_false_eq_true,and_true,H,Sum.elim_inr]

theorem pivot_twoSum_bits (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (B : Set (Fin (m+1))) (C : Set (Fin (n+1)))
    (h : (p∈B ∨ q∈C) ∧ ¬(p∈B ∧ q∈C)) :
    bitVec ((pivotIndexLeft p r '' B ∪ pivotIndexRight q r '' C) \ {r}) =
    mergedBits p q r 1 B C := by
  have E : pivotIndexLeft p r '' B ∩ pivotIndexRight q r '' C = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro i ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩
    have H : i∈Set.range (pivotIndexLeft p r)∩Set.range (pivotIndexRight q r) := ⟨⟨a,ha'⟩,⟨b,hb'⟩⟩
    rw [pivot_index_range_inter] at H
    have e : i=r := H
    have eqL := (ha'.trans e).trans (pivotIndexLeft_at p r).symm
    have eqR := (hb'.trans e).trans (pivotIndexRight_at q r).symm
    exact h.2 ⟨pivotIndexLeft_inj p r eqL ▸ ha, pivotIndexRight_inj q r eqR ▸ hb⟩
  have K : parallelMerge r (pivotIndexLeft p r '' B) (pivotIndexRight q r '' C) =
      (pivotIndexLeft p r '' B ∪ pivotIndexRight q r '' C) \ {r} := by
    simp only [parallelMerge,E,union_empty]
  rw [←K]
  exact pivot_parallel_bits p q r B C h.1

#print axioms pivot_parallel_bits
#print axioms pivot_twoSum_bits
end KiwiLean.Speyer.Structure
