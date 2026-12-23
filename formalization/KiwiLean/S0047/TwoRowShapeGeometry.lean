import KiwiLean.S0047.SignedShapeSemigroup
import KiwiLean.S0047.DominatingCyclic

/-! Explicit two-row and rectangular Young diagrams, with row/column formulas,
all degree allocations, and the exact reconstruction of a staircase from the
four-row seed plus the residual staircase and four-column rectangle. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns
open KiwiLean.S0047.Cut

def rect (height width : ℕ) := columnShape (List.replicate width height)
def twoRow (n j : ℕ) := columnShape (List.replicate j 2 ++ List.replicate (n-2*j) 1)

theorem rect_row (h b i : ℕ) : (rect h b).rowLen i = if i<h then b else 0 := by
  simp [rect,columnShape_rowLen,List.countP_replicate]

lemma col_via_rows (α : YoungDiagram) (j r : ℕ) (H : ∀ i, j<α.rowLen i ↔ i<r) : α.colLen j = r := by
  apply eq_of_forall_lt_iff
  intro i
  exact YoungDiagram.mem_iff_lt_colLen.symm.trans (YoungDiagram.mem_iff_lt_rowLen.trans (H i))

theorem rect_col (h b j : ℕ) : (rect h b).colLen j = if j<b then h else 0 := by
  apply col_via_rows
  intro i; rw [rect_row]
  split_ifs <;> omega

theorem rect_card (h b : ℕ) : (rect h b).card=h*b := by simp [rect,columnShape_card,Nat.mul_comm]

theorem twoRow_row (n j i : ℕ) : (twoRow n j).rowLen i = (if i<2 then j else 0)+(if i<1 then n-2*j else 0) := by
  simp [twoRow,columnShape_rowLen,List.countP_replicate]

theorem twoRow_height (n j : ℕ) : (twoRow n j).colLen 0≤2 := by
  by_contra he
  have h : (2,0) ∈ twoRow n j := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have := YoungDiagram.mem_iff_lt_rowLen.mp h
  simp [twoRow_row] at this

theorem twoRow_card {n j : ℕ} (hj : 2*j≤n) : (twoRow n j).card=n := by
  simp [twoRow,columnShape_card,Nat.mul_comm]; omega

theorem twoRow_hAdd {n m i j : ℕ} (hi : 2*i≤n) (hj : 2*j≤m) :
    hAdd (twoRow n i) (twoRow m j) = twoRow (n+m) (i+j) := by
  apply eq_of_rows; intro k; rw [hAdd_row,twoRow_row,twoRow_row,twoRow_row]
  split_ifs <;> omega

theorem twoRow_shape {μ : YoungDiagram} (hh : μ.colLen 0≤2) : μ = twoRow μ.card (μ.rowLen 1) := by
  have H := rowPrefix_eq_card μ hh
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at H
  have K := μ.rowLen_anti 0 1 (by decide)
  apply eq_of_rows; intro k
  rw [twoRow_row]
  rcases k with _|k; · simp; omega
  rcases k with _|k; · simp
  rw [rowLen_zero_of_height_le _ (by omega)]
  simp

theorem rect_vAdd (h k b : ℕ) : vAdd (rect h b) (rect k b) = rect (h+k) b := by
  apply SetLike.ext; rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_colLen,YoungDiagram.mem_iff_lt_colLen,vAdd_col,rect_col,rect_col,rect_col]
  split_ifs <;> omega

def residual (h : ℕ) := hAdd (staircase h) (rect h 4)

theorem residual_col (h j : ℕ) : (residual h).colLen j = if j<4 then h else h+4-j := by
  apply col_via_rows; intro i
  rw [residual,hAdd_row,staircase_rowLen,rect_row]
  split_ifs <;> omega

theorem residual_reconstruct (h : ℕ) : vAdd (staircase 4) (residual h) = staircase (h+4) := by
  apply SetLike.ext; rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_colLen,YoungDiagram.mem_iff_lt_colLen,vAdd_col,staircase_colLen,residual_col,staircase_colLen]
  split_ifs <;> omega

theorem residual_card (h : ℕ) : (residual h).card = (staircase h).card+4*h := by
  rw [residual,hAdd_card,rect_card,Nat.mul_comm]

theorem positive_twoRow (h : ℕ) (hh : 1≤h) (j : ℕ) (hj : 2*j ≤ (staircase h).card) :
    Occurs (staircase h) (twoRow (staircase h).card j) true := by
  let a := stairTableau h
  let t := canonicalTableau _ (twoRow_card hj)
  exact Occurs.from_one a t (two_row_symmetric_cyclic h hh t (twoRow_height _ _)).ambient

#print axioms positive_twoRow
#print axioms residual_reconstruct
end
end KiwiLean.S0047.Shape
