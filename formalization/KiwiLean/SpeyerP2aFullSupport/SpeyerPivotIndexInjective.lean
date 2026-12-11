module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotIndicators

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {m n : ℕ}

theorem bases_eq_off_one {α : Type*} (M : Matroid α) (p : α) {B C : Set α}
    (hB : M.IsBase B) (hC : M.IsBase C) (h : ∀ i, i ≠ p → (i∈B ↔ i∈C)) : B=C := by
  by_cases hp : p∈B
  · symm
    apply hC.eq_of_subset_isBase hB
    intro i hi
    rcases eq_or_ne i p with rfl | H
    · exact hp
    · exact (h i H).mpr hi
  · apply hB.eq_of_subset_isBase hC
    intro i hi
    exact (h i (fun H => hp (H ▸ hi))).mp hi

theorem merge_bits_pair_injective (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    {B B' : Set (Fin (m+1))} {C C' : Set (Fin (n+1))}
    (hB : M.IsBase B) (hB' : M.IsBase B') (hC : N.IsBase C) (hC' : N.IsBase C')
    (δ δ' : ℤ)
    (H : mergedBits p q r δ B C = mergedBits p q r δ' B' C') : B=B' ∧ C=C' := by
  have E {α : Type} (F G : Set α) (i : α) (h : bitVec F i = bitVec G i) : i∈F ↔ i∈G := by
    by_cases hf : i∈F <;> by_cases hg : i∈G <;> simp_all [bitVec]
  constructor
  · apply bases_eq_off_one M p hB hB'
    intro i hi
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    apply E
    simpa [mergedBits] using congrFun H (r.succAbove (finSumFinEquiv (.inl j)))
  · apply bases_eq_off_one N q hC hC'
    intro i hi
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    apply E
    simpa [mergedBits] using congrFun H (r.succAbove (finSumFinEquiv (.inr j)))

#print axioms merge_bits_pair_injective
end KiwiLean.Speyer.Structure
