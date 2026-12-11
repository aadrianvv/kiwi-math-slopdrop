import KiwiLean.PermutationCompression.Wave42_6SparseProbability
import Mathlib.Data.Fin.Tuple.Embedding

namespace KiwiLean.Wave42_6
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem permMean_one_image (f : α → ℝ) (i : α) :
    permMean (fun p => f (p i)) = (∑ a : α, f a) / Fintype.card α := by
  let : MulAction.IsPretransitive (Equiv.Perm α) α :=
    (MulAction.is_one_pretransitive_iff (G:=Equiv.Perm α) (α:=α)).mp
      (Equiv.Perm.isMultiplyPretransitive α 1)
  exact action_average f i

theorem permMean_two_images (f : α → α → ℝ) {i j : α} (h : i ≠ j) :
    permMean (fun p => f (p i) (p j)) =
      (∑ ij ∈ (Finset.univ : Finset α).offDiag, f ij.1 ij.2) /
        ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ)-1)) := by
  let A : Equiv (Fin 2 ↪ α) {ab : α × α // ab.1 ≠ ab.2} := Function.Embedding.twoEmbeddingEquiv
  let e := A.symm ⟨(i,j),h⟩
  have E := permutation_embedding_average (t:=2) (fun u => f (u 0) (u 1)) e
  have e0 : e 0 = i := congrArg (fun u : {ab : α × α // ab.1 ≠ ab.2} => u.val.1)
    (A.apply_symm_apply _)
  have e1 : e 1 = j := congrArg (fun u : {ab : α × α // ab.1 ≠ ab.2} => u.val.2)
    (A.apply_symm_apply _)
  simp only [Function.Embedding.smul_apply,e0,e1,Fintype.card_embedding_eq,
    Fintype.card_fin,Nat.cast_descFactorial_two] at E
  unfold permMean
  change (∑ p : Equiv.Perm α, f (p i) (p j)) / Fintype.card (Equiv.Perm α) = _ at E
  rw [E]
  congr 1
  have H := Equiv.sum_comp A (fun ab => f ab.val.1 ab.val.2)
  change (∑ u : Fin 2 ↪ α, f (u 0) (u 1)) = _ at H
  rw [H]
  exact (Finset.sum_subtype (p:=fun ab : α×α => ab.1≠ab.2)
    ((Finset.univ : Finset α).offDiag) (by intro a; simp [Finset.mem_offDiag])
    (fun ab => f ab.1 ab.2)).symm

#print axioms permMean_one_image
#print axioms permMean_two_images
end KiwiLean.Wave42_6
