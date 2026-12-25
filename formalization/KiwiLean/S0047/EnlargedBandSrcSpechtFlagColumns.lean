import KiwiLean.S0047.EnlargedBandSrcSupportCommonBasis
import OAI.RepresentationTheory.Saxl.CoordinateSector
import OAI.RepresentationTheory.Saxl.Model
import OAI.RepresentationTheory.Saxl.Polytabloid
import OAI.RepresentationTheory.Saxl.PositionSplit
import OAI.RepresentationTheory.Saxl.RepeatedProjection
import OAI.RepresentationTheory.Saxl.SpechtDuality
import OAI.RepresentationTheory.UniversalSquare.Specht.ColumnReorder
import OAI.RepresentationTheory.UniversalSquare.Specht.FlagColumns

/-! Scoped Apache-2.0 port from OpenAI Universal Tensor Squares, Specht/FlagColumns.
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare/Specht/FlagColumns.lean .
Only dependencies of the enlarged-staircase marked band are included; see
formalization/optional/s0047-split-square/LICENSE-openai-math. -/

namespace OAI

/-! Flag Columns. -/

section

noncomputable section
open scoped TensorProduct
namespace Saxl.FlagColumns
open Columns

def tensorList {α : Type*} (k : α → ℕ) {d : ℕ}
    (v : ∀ a, WordSpace (k a) d) : (as : List α) → WordSpace (as.map k).sum d
  | [] => fun _ => 1
  | a::as => positionProduct finSumFinEquiv.symm (v a) (tensorList k v as)

lemma blocks_pair_tensorList {α : Type*} (k : α → ℕ) {d : ℕ}
    (v : ∀ a, WordSpace (k a) d) (as : List α) (N : ℕ → Fin d → ℂ) :
    dotProduct (blocks (as.map k) N) (tensorList k v as) =
      (as.map (fun a => dotProduct (wedge (k a) N) (v a))).prod := by
  induction as with
  | nil =>
    change dotProduct (blocks [] N) (fun _ => (1 : ℂ)) = 1
    rw [blocks_nil]
    change (∑ _ : Fin 0 → Fin d, (1:ℂ) * 1) = 1
    simp
  | cons a as ih =>
    change dotProduct (blocks (k a :: as.map k) N)
      (positionProduct finSumFinEquiv.symm (v a) (tensorList k v as)) = _
    rw [blocks_cons]
    change dotProduct
      (positionProduct (n := k a + (as.map k).sum) finSumFinEquiv.symm
        (wedge (k a) N) (blocks (as.map k) N))
      (positionProduct finSumFinEquiv.symm (v a) (tensorList k v as)) = _
    rw [positionProduct_pair, ih]
    rfl

lemma altWord_injective_base {n d : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (a : Fin n → Fin d) (ha : Function.Injective a) : altWord G a a = 1 := by
  classical
  let := Fintype.ofFinite G
  unfold altWord
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single 1]
  · simp [wordRep]
  · intro g hg hne
    have hn : a ∘ (g : Equiv.Perm (Fin n)) ≠ a := by
      intro he
      apply hne
      apply Subtype.ext
      apply Equiv.ext
      intro i
      exact ha (congrFun he i)
    change signC g.val * (Pi.single a (1 : ℂ) : WordSpace n d)
      (a ∘ g.val) = 0
    rw [Pi.single_eq_of_ne hn, mul_zero]
  · simp

lemma altWord_real {n d : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (a : Fin n → Fin d) : star (altWord G a) = altWord G a := by
  classical
  let := Fintype.ofFinite G
  funext w
  simp only [altWord, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    star_sum, star_mul]
  apply Finset.sum_congr rfl
  intro g hg
  simp [signC, wordRep, Pi.single_apply]

lemma wedge_eq_mapped_alt {r d : ℕ} (h : r ≤ d) (N : ℕ → Fin d → ℂ) :
    wedge r N = wordMap (fun i a => N i.val a)
      (altWord (⊤ : Subgroup (Equiv.Perm (Fin r))) (Fin.castLE h)) := by
  classical
  rw [altWord_inverse_sum, map_sum]
  unfold wedge
  symm
  let := Fintype.ofFinite (⊤ : Subgroup (Equiv.Perm (Fin r)))
  let e : (⊤ : Subgroup (Equiv.Perm (Fin r))) ≃ Equiv.Perm (Fin r) :=
    { toFun := Subtype.val
      invFun := fun π => ⟨π, Subgroup.mem_top π⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Fintype.sum_equiv e
  intro π
  simp only [map_smul]
  congr 1
  funext w
  rw [wordMap_single]
  rfl

theorem common_flag_tensorList {α : Type*} (k : α → ℕ) (d : ℕ)
    (v : ∀ a, WordSpace (k a) d) (as : List α)
    (hd : ∀ a ∈ as, k a ≤ d)
    (h : ∀ a ∈ as, ∃ N : ℕ → Fin d → ℂ,
      dotProduct (wedge (k a) N) (v a) ≠ 0) :
    ∃ L : Fin d → Fin d → ℂ, (Matrix.of L).det ≠ 0 ∧
      dotProduct (blocks (as.map k) (fun i a => if hi : i < d then L ⟨i,hi⟩ a else 0))
        (tensorList k v as) ≠ 0 := by
  classical
  let ι := {a // a ∈ as}
  let : Fintype ι := Fintype.ofFinite _
  let x : ∀ a : ι, WordSpace (k a.val) d := fun a =>
    altWord ⊤ (Fin.castLE (hd a.val a.property))
  have hx (a : ι) : ∃ L : Fin d → Fin d → ℂ,
      dotProduct (wordMap L (x a)) (v a.val) ≠ 0 := by
    obtain ⟨N,hN⟩ := h a.val a.property
    refine ⟨fun i j => N i.val j, ?_⟩
    rwa [← wedge_eq_mapped_alt (hd a.val a.property)]
  obtain ⟨L,hL,hp⟩ := wordMap_common_invertible (fun a : ι => k a.val) d x
    (fun a => v a.val) hx
  refine ⟨L,hL,?_⟩
  rw [blocks_pair_tensorList]
  apply List.prod_ne_zero
  intro hz
  obtain ⟨a,ha,heq⟩ := List.mem_map.mp hz
  have he : wedge (k a) (fun i b => if hi : i < d then L ⟨i,hi⟩ b else 0) =
      wordMap L (x ⟨a,ha⟩) := by
    rw [wedge_eq_mapped_alt (hd a ha)]
    have hn : (fun (i : Fin d) b => if hi : i.val < d then L ⟨i.val,hi⟩ b else 0) = L := by
      funext i b
      exact dite_eq_left i.isLt
    rw [hn]
  exact hp ⟨a,ha⟩ (he ▸ heq)

end Saxl.FlagColumns
end
end

end OAI
