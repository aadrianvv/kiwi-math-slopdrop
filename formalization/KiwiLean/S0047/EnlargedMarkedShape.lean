import OAI.RepresentationTheory.Saxl.HighProjection
import KiwiLean.S0047.EnlargedStaircase
/-!
Scoped port of OpenAI's Universal Tensor Squares (Support/Candidate, Support/AttachmentTransfer),
https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare .
Apache-2.0; see formalization/optional/s0047-split-square/LICENSE-openai-math.
Only declarations needed for the signed marked-triangle cut are included.
-/
namespace OAI.UniversalTensorSquare
noncomputable section
def rectangle (a b : ℕ) : YoungDiagram where
  cells := Finset.range a ×ˢ Finset.range b
  isLowerSet := by
    intro x y hxy hy
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hy ⊢
    exact ⟨lt_of_le_of_lt hxy.1 hy.1, lt_of_le_of_lt hxy.2 hy.2⟩

@[simp] lemma mem_rectangle {a b i j : ℕ} :
    (i, j) ∈ rectangle a b ↔ i < a ∧ j < b := by
  change (i, j) ∈ Finset.range a ×ˢ Finset.range b ↔ _
  simp

def candidateArm (M b δ : ℕ) : YoungDiagram :=
  rectangle 1 (M + b + δ) ⊔ rectangle 2 (M - 1 + b)

def candidate (M b δ : ℕ) : YoungDiagram :=
  Saxl.staircase M ⊔ candidateArm M b δ ⊔ (candidateArm M b δ).transpose

lemma mem_candidate {M b δ i j : ℕ} :
    (i, j) ∈ candidate M b δ ↔
      i + j < M ∨
      (i < 1 ∧ j < M + b + δ) ∨ (i < 2 ∧ j < M - 1 + b) ∨
      (j < 1 ∧ i < M + b + δ) ∨ (j < 2 ∧ i < M - 1 + b) := by
  simp only [candidate, candidateArm, YoungDiagram.mem_sup, Saxl.mem_staircase,
    mem_rectangle, YoungDiagram.mem_transpose, Prod.swap_prod_mk]
  tauto

@[simp] lemma candidate_transpose (M b δ : ℕ) :
    (candidate M b δ).transpose = candidate M b δ := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  simp only [YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_candidate]
  omega

def candidateLengths (M b δ i : ℕ) : ℕ :=
  if i = 0 then M + b + δ else
  if i = 1 then M - 1 + b else
  if i < M - 2 then M - i else
  if i < M - 1 + b then 2 else
  if i < M + b + δ then 1 else 0

lemma candidate_rowLen (M b δ i : ℕ) (hM : 4 ≤ M) :
    (candidate M b δ).rowLen i = candidateLengths M b δ i := by
  have hh (j : ℕ) : j < (candidate M b δ).rowLen i ↔ j < candidateLengths M b δ i := by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_candidate]
    unfold candidateLengths
    split_ifs <;> omega
  apply le_antisymm
  · by_contra hn
    have := (hh _).mp (Nat.lt_of_not_ge hn)
    omega
  · by_contra hn
    have := (hh _).mpr (Nat.lt_of_not_ge hn)
    omega

lemma candidate_colLen (M b δ i : ℕ) (hM : 4 ≤ M) :
    (candidate M b δ).colLen i = candidateLengths M b δ i := by
  rw [← YoungDiagram.rowLen_transpose, candidate_transpose]
  exact candidate_rowLen M b δ i hM

end
end OAI.UniversalTensorSquare
namespace OAI.Saxl
noncomputable section
open scoped TensorProduct
def rowColumnWord {n : ℕ} {α : YoungDiagram} (t : Tableau n α) :
    WordSpace n (α.transpose.colLen 0 * α.colLen 0) :=
  wordTensor _ _ _ (polytabloid (transposeTableau t) ⊗ₜ[ℂ] polytabloid t)

def rowColumnCyclic {n : ℕ} {α : YoungDiagram} (t : Tableau n α) :=
  cyclic (wordRep n (α.transpose.colLen 0 * α.colLen 0)) (rowColumnWord t)

end
end OAI.Saxl

namespace KiwiLean.S0047
open OAI.UniversalTensorSquare
theorem candidate_eq_enlarged (M b δ:ℕ) (H:4≤M):
    candidate M b δ=enlarged M b (δ+1) H (by omega):=by
  apply SetLike.ext;rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_colLen,YoungDiagram.mem_iff_lt_colLen,
    candidate_colLen _ _ _ _ H,enlarged_colLen]
  unfold candidateLengths enlargedHeight
  split_ifs <;> omega
end KiwiLean.S0047
