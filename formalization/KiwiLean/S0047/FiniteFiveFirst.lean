import KiwiLean.S0047.FiniteFivePaths

/-! Verification of the signed packet inequalities for targets with five rows. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetFive44x0 :
    FiveData 34 [4,2,1] [8,6,5,4,4,3,2,2,1,1,1] 8 8 6 5 8 16 22 27 := by decide +kernel
private theorem packetFive44x1 :
    FiveData 34 [4,2,1,1] [7,6,5,4,4,3,2,2,1,1,1] 8 7 6 5 8 15 21 26 := by decide +kernel
private theorem packetFive44x2 :
    FiveData 34 [5,2,1,1] [7,6,5,4,3,3,2,2,1,1,1] 7 6 6 5 7 13 19 24 := by decide +kernel

theorem fiveAt44 {μ : YoungDiagram} (t : Tableau 44 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 34) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 44 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=34) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive44x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact five_transfer (i:=34) fiveAtom4_2_1_1x2_2_2_1_1 (by decide) packetFive44x1 t height
      (by omega) (by omega)
  exact five_transfer (i:=34) fiveAtom5_2_1_1x2_2_2_2_1 (by decide) packetFive44x2 t height
    (by omega) (by omega)

private theorem packetFive46x0 :
    FiveData 36 [4,3,1] [8,6,5,4,4,3,3,2,1,1,1] 8 8 6 6 8 16 22 28 := by decide +kernel
private theorem packetFive46x1 :
    FiveData 36 [4,3,1,1] [7,6,5,4,4,3,3,2,1,1,1] 8 7 6 6 8 15 21 27 := by decide +kernel
private theorem packetFive46x2 :
    FiveData 36 [3,2,1,1] [11,8,7,5,4,3,1] 11 8 7 5 11 19 26 31 := by decide +kernel
private theorem packetFive46x3 :
    FiveData 36 [5,3,1,1] [7,6,5,4,3,3,3,2,1,1,1] 9 7 6 5 9 16 22 27 := by decide +kernel

theorem fiveAt46 {μ : YoungDiagram} (t : Tableau 46 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 36) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 46 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact five_transfer (i:=36) fiveAtom4_3_1x2_2_2_1_1 (by decide) packetFive46x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=36) fiveAtom4_3_1_1x2_2_2_2_1 (by decide) packetFive46x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0+μ.rowLen 1 ≥ 23
  · exact five_transfer (i:=36) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive46x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0 ≥ 11
  · exact five_transfer (i:=36) fiveAtom5_3_1_1x2_2_2_2_2 (by decide) packetFive46x3 t height
      (by omega) (by omega)
  exact five_from_rows (i:=36) fivePath46x0 height (by omega)

private theorem packetFive47x0 :
    FiveData 37 [6,4,1] [7,6,5,4,4,3,3,2,1,1] 8 7 6 6 8 15 21 27 := by decide +kernel
private theorem packetFive47x1 :
    FiveData 37 [3,2,1,1] [10,8,7,6,5,4] 10 8 7 6 10 18 25 31 := by decide +kernel
private theorem packetFive47x2 :
    FiveData 37 [3,2,1] [10,8,7,6,5,4,1] 10 8 7 6 10 18 25 31 := by decide +kernel
private theorem packetFive47x3 :
    FiveData 37 [7,4,1] [7,6,5,4,4,3,2,2,1,1] 8 7 6 5 8 15 21 26 := by decide +kernel

theorem fiveAt47 {μ : YoungDiagram} (t : Tableau 47 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+8) :
    Both (finiteSource 37) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 47 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact five_transfer (i:=37) fiveAtom6_4_1x3_3_3_1_1 (by decide) packetFive47x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=37) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive47x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=37) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive47x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=37) fiveAtom6_4_1x3_3_2_2_1 (by decide) packetFive47x0 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0 ≥ 11
  · exact five_transfer (i:=37) fiveAtom7_4_1x3_3_3_2_1 (by decide) packetFive47x3 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 11
  · by_cases cut1 : μ.rowLen 2 < 10
    · exact five_from_rows (i:=37) fivePath47x0 height (by omega)
    by_cases cut2 : μ.rowLen 3 < 10
    · exact five_from_rows (i:=37) fivePath47x1 height (by omega)
    exact five_from_rows (i:=37) fivePath47x2 height (by omega)
  by_cases cut1 : μ.rowLen 1 < 11
  · by_cases cut2 : μ.rowLen 1 < 10
    · exact five_from_rows (i:=37) fivePath47x3 height (by omega)
    exact five_from_rows (i:=37) fivePath47x4 height (by omega)
  by_cases cut2 : μ.rowLen 2 < 11
  · exact five_from_rows (i:=37) fivePath47x5 height (by omega)
  exact five_from_rows (i:=37) fivePath47x6 height (by omega)

private theorem packetFive48x0 :
    FiveData 38 [4,2,1] [8,7,6,4,4,3,3,2,2,1,1] 8 8 7 6 8 16 23 29 := by decide +kernel
private theorem packetFive48x1 :
    FiveData 38 [4,3,1] [8,7,5,4,4,3,3,2,2,1,1] 8 8 7 6 8 16 23 29 := by decide +kernel
private theorem packetFive48x2 :
    FiveData 38 [4,3,2] [8,6,5,4,4,3,3,2,2,1,1] 8 8 6 6 8 16 22 28 := by decide +kernel
private theorem packetFive48x3 :
    FiveData 38 [3,2,1] [8,7,6,5,4,3,3,2,2,1,1] 8 7 6 6 8 15 21 27 := by decide +kernel

theorem fiveAt48 {μ : YoungDiagram} (t : Tableau 48 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 38) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 48 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=38) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive48x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact five_transfer (i:=38) fiveAtom4_3_1x2_2_2_1_1 (by decide) packetFive48x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=38) fiveAtom4_3_2x2_2_2_2_1 (by decide) packetFive48x2 t height
      (by omega) (by omega)
  exact five_transfer (i:=38) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive48x3 t height
    (by omega) (by omega)

private theorem packetFive49x0 :
    FiveData 39 [6,4,1] [8,6,5,4,4,3,3,2,1,1,1] 8 8 6 6 8 16 22 28 := by decide +kernel
private theorem packetFive49x1 :
    FiveData 39 [3,2,1,1] [11,8,7,6,5,4,1] 11 8 7 6 11 19 26 32 := by decide +kernel
private theorem packetFive49x2 :
    FiveData 39 [6,4,1,1] [7,6,5,4,4,3,3,2,1,1,1] 8 7 6 6 8 15 21 27 := by decide +kernel
private theorem packetFive49x3 :
    FiveData 39 [5,3,1] [8,6,5,5,4,4,3,2,1,1,1] 10 8 8 6 10 18 26 32 := by decide +kernel

theorem fiveAt49 {μ : YoungDiagram} (t : Tableau 49 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 39) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 49 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact five_transfer (i:=39) fiveAtom6_4_1x3_3_3_1_1 (by decide) packetFive49x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0 ≥ 13
  · exact five_transfer (i:=39) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive49x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=39) fiveAtom6_4_1_1x3_3_2_2_2 (by decide) packetFive49x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=39) fiveAtom5_3_1x2_2_2_2_1 (by decide) packetFive49x3 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=39) fiveAtom6_4_1_1x3_3_3_2_1 (by decide) packetFive49x2 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 11
  · exact five_from_rows (i:=39) fivePath49x0 height (by omega)
  by_cases cut1 : μ.rowLen 1 < 11
  · by_cases cut2 : μ.rowLen 3 < 10
    · exact five_from_rows (i:=39) fivePath49x1 height (by omega)
    exact five_from_rows (i:=39) fivePath49x2 height (by omega)
  exact five_from_rows (i:=39) fivePath49x3 height (by omega)


#print axioms fiveAt49
end
end KiwiLean.S0047.FiniteCore
