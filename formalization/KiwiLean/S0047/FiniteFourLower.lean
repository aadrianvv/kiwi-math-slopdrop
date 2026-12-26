import KiwiLean.S0047.FiniteStripReconstructionTable
import KiwiLean.S0047.FiniteCutPaths
import KiwiLean.S0047.FiniteCutAtomsLarge
import KiwiLean.S0047.FiniteFourCut

/-! First three prefix tests and explicit residual paths at the remaining four low degrees. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packet23x0 : CutFits 13 [5,4,1] [4,3,2,1,1,1,1] 4 4 := by decide +kernel
private theorem packet23x1 : CutFits 13 [3,2,1] [7,5,4,1] 7 5 := by decide +kernel
private theorem packet23x2 : CutFits 13 [5,3,1] [4,3,2,2,1,1,1] 4 4 := by decide +kernel

private theorem fourAt23 {μ : YoungDiagram} (t : Tableau 23 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 13) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 23 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+2 ≤ μ.rowLen 2 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 21
  · exact cut_four (i:=13) atom541_3331 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet23x0 (by omega) (by omega) (by omega)
  by_cases test1 : μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 22
  · exact cut_four (i:=13) four_lower (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet23x1 (by omega) (by omega) (by omega)
  by_cases test2 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 19
  · exact cut_four (i:=13) atom531_3222 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet23x2 (by omega) (by omega) (by omega)
  by_cases test3 : μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 20
  · exact cut_four (i:=13) atom541_3322 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet23x0 (by omega) (by omega) (by omega)
  by_cases eq0 : μ.rowLen 0 = 6 ∧ μ.rowLen 1 = 6 ∧ μ.rowLen 2 = 6 ∧ μ.rowLen 3 = 5
  · exact four_from_rows (i:=13) path23x6665 height eq0
  by_cases eq1 : μ.rowLen 0 = 7 ∧ μ.rowLen 1 = 6 ∧ μ.rowLen 2 = 5 ∧ μ.rowLen 3 = 5
  · exact four_from_rows (i:=13) path23x7655 height eq1
  by_cases eq2 : μ.rowLen 0 = 7 ∧ μ.rowLen 1 = 7 ∧ μ.rowLen 2 = 5 ∧ μ.rowLen 3 = 4
  · exact four_from_rows (i:=13) path23x7754 height eq2
  exact four_from_rows (i:=13) path23x8555 height (by omega)

private theorem packet24x0 : CutFits 14 [5,4,1] [4,3,2,2,1,1,1] 4 4 := by decide +kernel

private theorem fourAt24 {μ : YoungDiagram} (t : Tableau 24 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 14) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 24 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+2 ≤ μ.rowLen 2 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 21
  · exact cut_four (i:=14) atom541_3331 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet24x0 (by omega) (by omega) (by omega)
  by_cases test1 : μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 21
  · exact cut_four (i:=14) atom541_4411 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet24x0 (by omega) (by omega) (by omega)
  by_cases test2 : μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 20
  · exact cut_four (i:=14) atom541_3322 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet24x0 (by omega) (by omega) (by omega)
  by_cases eq0 : μ.rowLen 0 = 6 ∧ μ.rowLen 1 = 6 ∧ μ.rowLen 2 = 6 ∧ μ.rowLen 3 = 6
  · exact four_from_rows (i:=14) path24x6666 height eq0
  by_cases eq1 : μ.rowLen 0 = 7 ∧ μ.rowLen 1 = 6 ∧ μ.rowLen 2 = 6 ∧ μ.rowLen 3 = 5
  · exact four_from_rows (i:=14) path24x7665 height eq1
  exact four_from_rows (i:=14) path24x7755 height (by omega)

private theorem packet26x0 : CutFits 16 [6,4,2] [4,3,2,2,1,1,1] 4 4 := by decide +kernel
private theorem packet26x1 : CutFits 16 [7,4,2] [4,3,2,2,1,1] 4 4 := by decide +kernel

private theorem fourAt26 {μ : YoungDiagram} (t : Tableau 26 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 16) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 26 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3 ≥ 3 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 21
  · exact cut_four (i:=16) turn_forty_two (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet26x0 (by omega) (by omega) (by omega)
  by_cases test1 : μ.rowLen 2+4 ≤ μ.rowLen 1
  · exact cut_four (i:=16) atom642_5511 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet26x0 (by omega) (by omega) (by omega)
  by_cases test2 : μ.rowLen 3+3 ≤ μ.rowLen 2
  · exact cut_four (i:=16) atom742_4441 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet26x1 (by omega) (by omega) (by omega)
  by_cases eq0 : μ.rowLen 0 = 7 ∧ μ.rowLen 1 = 7 ∧ μ.rowLen 2 = 6 ∧ μ.rowLen 3 = 6
  · exact four_from_rows (i:=16) path26x7766 height eq0
  exact four_from_rows (i:=16) path26x8666 height (by omega)

private theorem packet28x0 : CutFits 18 [3,2,1] [7,6,5,4] 7 6 := by decide +kernel
private theorem packet28x1 : CutFits 18 [4,2,1] [7,6,5,3] 7 6 := by decide +kernel
private theorem packet28x2 : CutFits 18 [6,5,3] [4,3,2,2,1,1,1] 4 4 := by decide +kernel

private theorem fourAt28 {μ : YoungDiagram} (t : Tableau 28 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 18) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 28 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 24
  · exact cut_four (i:=18) four_lower (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet28x0 (by omega) (by omega) (by omega)
  by_cases test1 : μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 25
  · exact cut_four (i:=18) atom421_2221 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet28x1 (by omega) (by omega) (by omega)
  by_cases test2 : μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 24
  · exact cut_four (i:=18) atom653_4442 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet28x2 (by omega) (by omega) (by omega)
  by_cases test3 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 23
  · exact cut_four (i:=18) turn38_high (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet28x2 (by omega) (by omega) (by omega)
  by_cases test4 : μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 23
  · exact cut_four (i:=18) atom653_5333 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet28x2 (by omega) (by omega) (by omega)
  by_cases eq0 : μ.rowLen 0 = 7 ∧ μ.rowLen 1 = 7 ∧ μ.rowLen 2 = 7 ∧ μ.rowLen 3 = 7
  · exact four_from_rows (i:=18) path28x7777 height eq0
  by_cases eq1 : μ.rowLen 0 = 8 ∧ μ.rowLen 1 = 7 ∧ μ.rowLen 2 = 7 ∧ μ.rowLen 3 = 6
  · exact four_from_rows (i:=18) path28x8776 height eq1
  by_cases eq2 : μ.rowLen 0 = 8 ∧ μ.rowLen 1 = 8 ∧ μ.rowLen 2 = 6 ∧ μ.rowLen 3 = 6
  · exact four_from_rows (i:=18) path28x8866 height eq2
  by_cases eq3 : μ.rowLen 0 = 9 ∧ μ.rowLen 1 = 7 ∧ μ.rowLen 2 = 6 ∧ μ.rowLen 3 = 6
  · exact four_from_rows (i:=18) path28x9766 height eq3
  exact four_from_rows (i:=18) path28x10666 height (by omega)


theorem four_lower_indices (s : Fin 49)
    (active : (stripIndex s).val = 13 ∨ (stripIndex s).val = 14 ∨ (stripIndex s).val = 16 ∨ (stripIndex s).val = 18)
    {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ)
    (height : μ.colLen 0 = 4) (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s) :
    Both (finiteSource (stripIndex s)) μ := by
  unfold stripIndex at active
  simp only at active
  have cases : s = 7 ∨ s = 8 ∨ s = 10 ∨ s = 12 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · rw [show stripGap 7 = 6 by decide +kernel] at thin
    exact fourAt23 t height thin
  · rw [show stripGap 8 = 2 by decide +kernel] at thin
    exact fourAt24 t height thin
  · rw [show stripGap 10 = 4 by decide +kernel] at thin
    exact fourAt26 t height thin
  · rw [show stripGap 12 = 6 by decide +kernel] at thin
    exact fourAt28 t height thin

#print axioms four_lower_indices
end
end KiwiLean.S0047.FiniteCore
