import KiwiLean.S0047.FiniteFivePaths

/-! Verification of the signed packet inequalities for targets with five rows. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetFive50x0 :
    FiveData 40 [4,2,1] [8,7,6,5,4,4,3,2,2,1,1] 8 8 7 6 8 16 23 29 := by decide +kernel
private theorem packetFive50x1 :
    FiveData 40 [4,3,1] [8,7,5,5,4,4,3,2,2,1,1] 10 8 8 7 10 18 26 33 := by decide +kernel
private theorem packetFive50x2 :
    FiveData 40 [3,2,1] [11,9,7,6,4,4,2,1] 11 9 8 7 11 20 28 35 := by decide +kernel
private theorem packetFive50x3 :
    FiveData 40 [4,3,2] [8,6,5,5,4,4,3,2,2,1,1] 10 8 8 6 10 18 26 32 := by decide +kernel
private theorem packetFive50x4 :
    FiveData 40 [7,4,1] [8,7,5,4,3,3,2,2,2,1,1] 8 7 6 6 8 15 21 27 := by decide +kernel

theorem fiveAt50 {μ : YoungDiagram} (t : Tableau 50 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+8) :
    Both (finiteSource 40) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 50 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=40) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive50x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=40) fiveAtom4_3_1x2_2_2_1_1 (by decide) packetFive50x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 13
  · exact five_transfer (i:=40) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive50x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=40) fiveAtom4_3_2x2_2_2_2_1 (by decide) packetFive50x3 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact five_transfer (i:=40) fiveAtom7_4_1x3_3_3_2_1 (by decide) packetFive50x4 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 11
  · exact five_from_rows (i:=40) fivePath50x0 height (by omega)
  by_cases cut1 : μ.rowLen 1 < 11
  · exact five_from_rows (i:=40) fivePath50x1 height (by omega)
  exact five_from_rows (i:=40) fivePath50x2 height (by omega)

private theorem packetFive51x0 :
    FiveData 41 [6,4,1] [8,7,5,4,4,3,3,2,2,1,1] 8 8 7 6 8 16 23 29 := by decide +kernel
private theorem packetFive51x1 :
    FiveData 41 [4,2,1] [8,7,6,5,5,4,3,2,2,1,1] 10 8 7 6 10 18 25 31 := by decide +kernel
private theorem packetFive51x2 :
    FiveData 41 [3,2,1] [11,9,7,6,5,4,2,1] 11 9 7 6 11 20 27 33 := by decide +kernel
private theorem packetFive51x3 :
    FiveData 41 [5,3,1] [8,7,5,5,4,4,3,2,2,1,1] 10 8 8 7 10 18 26 33 := by decide +kernel
private theorem packetFive51x4 :
    FiveData 41 [6,4,2] [8,6,5,4,4,3,3,2,2,1,1] 8 8 6 6 8 16 22 28 := by decide +kernel

theorem fiveAt51 {μ : YoungDiagram} (t : Tableau 51 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 41) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 51 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact five_transfer (i:=41) fiveAtom6_4_1x3_3_3_1_1 (by decide) packetFive51x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=41) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive51x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 13
  · exact five_transfer (i:=41) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive51x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=41) fiveAtom5_3_1x2_2_2_2_1 (by decide) packetFive51x3 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=41) fiveAtom6_4_1x3_3_2_2_1 (by decide) packetFive51x0 t height
      (by omega) (by omega)
  by_cases test5 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact five_transfer (i:=41) fiveAtom6_4_2x3_3_3_2_1 (by decide) packetFive51x4 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 1 < 11
  · exact five_from_rows (i:=41) fivePath51x0 height (by omega)
  exact five_from_rows (i:=41) fivePath51x1 height (by omega)

private theorem packetFive52x0 :
    FiveData 42 [4,2,1] [9,7,6,5,4,4,3,2,2,1,1,1] 9 8 7 6 9 17 24 30 := by decide +kernel
private theorem packetFive52x1 :
    FiveData 42 [4,2,1,1] [8,7,6,5,4,4,3,2,2,1,1,1] 8 8 7 6 8 16 23 29 := by decide +kernel
private theorem packetFive52x2 :
    FiveData 42 [4,3,1,1] [8,7,5,5,4,4,3,2,2,1,1,1] 10 8 8 7 10 18 26 33 := by decide +kernel

theorem fiveAt52 {μ : YoungDiagram} (t : Tableau 52 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 42) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 52 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=42) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive52x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact five_transfer (i:=42) fiveAtom4_2_1_1x2_2_2_1_1 (by decide) packetFive52x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=42) fiveAtom4_3_1_1x2_2_2_2_1 (by decide) packetFive52x2 t height
      (by omega) (by omega)
  exact five_from_rows (i:=42) fivePath52x0 height (by omega)

private theorem packetFive53x0 :
    FiveData 43 [4,2,1] [9,7,6,5,5,4,3,2,2,1,1,1] 10 9 7 6 10 19 26 32 := by decide +kernel
private theorem packetFive53x1 :
    FiveData 43 [5,2,1,1] [8,7,6,5,4,4,3,2,2,1,1,1] 8 8 7 6 8 16 23 29 := by decide +kernel
private theorem packetFive53x2 :
    FiveData 43 [4,2,1,1] [8,7,6,5,5,4,3,2,2,1,1,1] 10 8 7 6 10 18 25 31 := by decide +kernel

theorem fiveAt53 {μ : YoungDiagram} (t : Tableau 53 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 43) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 53 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=43) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive53x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=43) fiveAtom5_2_1_1x2_2_2_2_1 (by decide) packetFive53x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=43) fiveAtom4_2_1_1x2_2_2_1_1 (by decide) packetFive53x2 t height
      (by omega) (by omega)
  exact five_from_rows (i:=43) fivePath53x0 height (by omega)

private theorem packetFive54x0 :
    FiveData 44 [4,3,1] [9,7,6,5,4,4,3,3,2,1,1,1] 9 8 7 6 9 17 24 30 := by decide +kernel
private theorem packetFive54x1 :
    FiveData 44 [4,3,1,1] [8,7,6,5,4,4,3,3,2,1,1,1] 8 8 7 6 8 16 23 29 := by decide +kernel
private theorem packetFive54x2 :
    FiveData 44 [3,2,1,1] [12,9,8,6,4,4,3,1] 12 9 8 8 12 21 29 37 := by decide +kernel
private theorem packetFive54x3 :
    FiveData 44 [4,3,3,1] [8,6,5,5,4,4,3,3,2,1,1,1] 10 8 8 6 10 18 26 32 := by decide +kernel

theorem fiveAt54 {μ : YoungDiagram} (t : Tableau 54 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+8) :
    Both (finiteSource 44) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 54 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact five_transfer (i:=44) fiveAtom4_3_1x2_2_2_1_1 (by decide) packetFive54x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=44) fiveAtom4_3_1_1x2_2_2_2_1 (by decide) packetFive54x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0+μ.rowLen 1 ≥ 25
  · exact five_transfer (i:=44) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive54x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 1+1 ≤ μ.rowLen 0
  · exact five_transfer (i:=44) fiveAtom4_3_3_1x3_2_2_2_2 (by decide) packetFive54x3 t height
      (by omega) (by omega)
  exact five_transfer (i:=44) fiveAtom4_3_1_1x3_3_1_1_1 (by decide) packetFive54x1 t height
    (by omega) (by omega)


#print axioms fiveAt54
end
end KiwiLean.S0047.FiniteCore
