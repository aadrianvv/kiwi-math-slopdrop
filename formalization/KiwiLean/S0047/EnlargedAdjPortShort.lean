import OAI.RepresentationTheory.Saxl.BandPairing
/-!
Scoped port of OpenAI's Universal Tensor Squares (Specht/ShortColumns),
https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare .
Apache-2.0; see formalization/optional/s0047-split-square/LICENSE-openai-math.
Only declarations used by the adjacent-column projection are included.
-/
namespace OAI.Saxl.ShortColumns
noncomputable section
open scoped TensorProduct

def shape (b δ : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens [b+δ,b] (by apply List.Pairwise.sortedGE; simp)

lemma mem_shape (b δ i j : ℕ) :
    (i,j) ∈ shape b δ ↔ (i = 0 ∧ j < b+δ) ∨ (i = 1 ∧ j < b) := by
  simp only [shape, YoungDiagram.mem_ofRowLens, List.length_cons, List.length_nil]
  constructor
  · rintro ⟨h,hj⟩
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp_all
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩) <;> simp_all

lemma height_le (b δ : ℕ) : (shape b δ).colLen 0 ≤ 2 := by
  by_contra h
  have hm : (2,0) ∈ shape b δ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  simp only [mem_shape] at hm
  omega

def oddTableau (b : ℕ) : Tableau (2*b+1) (shape b 1) where
  toFun i := if hi : i.val = 0 then ⟨(0,b), (mem_shape b 1 0 b).mpr (Or.inl ⟨rfl, by omega⟩)⟩
    else ⟨((i.val+1)%2,(i.val-1)/2), (mem_shape _ _ _ _).mpr (by
      have ht := i.isLt
      rcases Nat.mod_two_eq_zero_or_one (i.val+1) with h | h
      · exact Or.inl ⟨h, by omega⟩
      · exact Or.inr ⟨h, by omega⟩)⟩
  invFun c := if h : c.val.2 = b then ⟨0,by omega⟩ else
    ⟨2*c.val.2+c.val.1+1, by
      have hc := (mem_shape b 1 c.val.1 c.val.2).mp c.property
      change 2*c.val.2+c.val.1+1 < 2*b+1
      change c.val.2 ≠ b at h
      omega⟩
  left_inv i := by
    dsimp only
    by_cases hi : i.val = 0
    · simp only [dite_eq_left hi, dite_true]
      apply Fin.ext
      exact hi.symm
    · simp only [dite_eq_right hi]
      have hj : (i.val-1)/2 ≠ b := by have ht := i.isLt; omega
      simp only [dite_eq_right hj]
      apply Fin.ext
      dsimp only
      omega
  right_inv c := by
    have hc := (mem_shape b 1 c.val.1 c.val.2).mp c.property
    dsimp only
    by_cases h : c.val.2 = b
    · simp only [dite_eq_left h, dite_true]
      apply Subtype.ext
      apply Prod.ext <;> dsimp only <;> omega
    · simp only [dite_eq_right h]
      have h' : 2*c.val.2+c.val.1+1 ≠ 0 := by omega
      simp only [dite_eq_right h']
      apply Subtype.ext
      apply Prod.ext <;> dsimp only <;> omega

lemma oddTableau_row (b : ℕ) (i : Fin (2*b+1)) :
    ((oddTableau b) i).val.1 = (PathLayer.base i).val := by
  simp only [oddTableau, Equiv.coe_fn_mk, PathLayer.base]
  split_ifs <;> rfl

end
end OAI.Saxl.ShortColumns
