import KiwiLean.S0047.FiniteFiveLowThirdPaths

/-! Verification of the signed packet inequalities for targets with five rows. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetFive29x0 :
    FiveData 19 [5,3,1] [5,4,3,2,2,2,1,1] 6 5 4 3 6 11 15 18 := by decide +kernel
private theorem packetFive29x1 :
    FiveData 19 [5,3,2,1] [4,3,3,2,2,2,1,1] 6 6 4 2 6 12 16 18 := by decide +kernel
private theorem packetFive29x2 :
    FiveData 19 [6,3,1] [5,4,3,2,2,1,1,1] 5 4 4 3 5 9 13 16 := by decide +kernel

theorem fiveAt29 {μ : YoungDiagram} (t : Tableau 29 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 19) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 29 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0 ≥ 8 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 21
  · exact five_transfer (i:=19) fiveAtom5_3_1x2_2_2_2_1 (by decide) packetFive29x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 2+2 ≤ μ.rowLen 1 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 22
  · exact five_transfer (i:=19) fiveAtom5_3_1x3_3_1_1_1 (by decide) packetFive29x0 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 22
  · exact five_transfer (i:=19) fiveAtom5_3_1x3_2_2_1_1 (by decide) packetFive29x0 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0+μ.rowLen 1 ≥ 18
  · exact five_transfer (i:=19) fiveAtom5_3_2_1x3_3_3_1_1 (by decide) packetFive29x1 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0 ≥ 8
  · exact five_transfer (i:=19) fiveAtom6_3_1x3_2_2_2_1 (by decide) packetFive29x2 t height
      (by omega) (by omega)
  by_cases test5 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 2+2 ≤ μ.rowLen 1
  · exact five_transfer (i:=19) fiveAtom6_3_1x4_3_1_1_1 (by decide) packetFive29x2 t height
      (by omega) (by omega)
  by_cases test6 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 15
  · exact five_transfer (i:=19) fiveAtom6_3_1x3_3_2_1_1 (by decide) packetFive29x2 t height
      (by omega) (by omega)
  by_cases test7 : μ.rowLen 0+μ.rowLen 1 ≥ 15
  · exact five_transfer (i:=19) fiveAtom6_3_1x4_2_2_1_1 (by decide) packetFive29x2 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 7
  · exact five_from_rows (i:=19) fivePath29x0 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 8
  · by_cases cut2 : μ.rowLen 1 < 7
    · by_cases cut3 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=19) fivePath29x1 height (by omega)
      exact five_from_rows (i:=19) fivePath29x2 height (by omega)
    by_cases cut3 : μ.rowLen 2 < 7
    · by_cases cut4 : μ.rowLen 2 < 6
      · exact five_from_rows (i:=19) fivePath29x3 height (by omega)
      by_cases cut5 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=19) fivePath29x4 height (by omega)
      exact five_from_rows (i:=19) fivePath29x5 height (by omega)
    by_cases cut4 : μ.rowLen 3 < 6
    · by_cases cut5 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=19) fivePath29x6 height (by omega)
      exact five_from_rows (i:=19) fivePath29x7 height (by omega)
    by_cases cut5 : μ.rowLen 3 < 7
    · exact five_from_rows (i:=19) fivePath29x8 height (by omega)
    exact five_from_rows (i:=19) fivePath29x9 height (by omega)
  by_cases cut2 : μ.rowLen 0 < 9
  · exact five_from_rows (i:=19) fivePath29x10 height (by omega)
  exact five_from_rows (i:=19) fivePath29x11 height (by omega)

private theorem packetFive30x0 :
    FiveData 20 [6,4,1] [5,4,3,2,2,1,1,1] 5 4 4 3 5 9 13 16 := by decide +kernel
private theorem packetFive30x1 :
    FiveData 20 [4,2,1] [5,4,4,3,3,2,1,1] 8 6 5 2 8 14 19 21 := by decide +kernel
private theorem packetFive30x2 :
    FiveData 20 [5,3,1] [5,4,3,3,2,2,1,1] 6 5 4 4 6 11 15 19 := by decide +kernel
private theorem packetFive30x3 :
    FiveData 20 [6,5,1] [5,4,3,2,1,1,1,1] 5 4 4 3 5 9 13 16 := by decide +kernel

theorem fiveAt30 {μ : YoungDiagram} (t : Tableau 30 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 20) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 30 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+2 ≤ μ.rowLen 2 ∧ μ.rowLen 0 ≥ 8
  · exact five_transfer (i:=20) fiveAtom6_4_1x3_3_3_1_1 (by decide) packetFive30x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 0 ≥ 10 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 24
  · exact five_transfer (i:=20) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive30x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 8 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 27
  · exact five_transfer (i:=20) fiveAtom5_3_1x2_2_2_2_1 (by decide) packetFive30x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 21
  · exact five_transfer (i:=20) fiveAtom6_5_1x3_3_2_2_2 (by decide) packetFive30x3 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 7
  · exact five_from_rows (i:=20) fivePath30x0 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 8
  · by_cases cut2 : μ.rowLen 1 < 7
    · exact five_from_rows (i:=20) fivePath30x1 height (by omega)
    by_cases cut3 : μ.rowLen 2 < 7
    · by_cases cut4 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=20) fivePath30x2 height (by omega)
      exact five_from_rows (i:=20) fivePath30x3 height (by omega)
    by_cases cut4 : μ.rowLen 3 < 6
    · exact five_from_rows (i:=20) fivePath30x4 height (by omega)
    by_cases cut5 : μ.rowLen 3 < 7
    · exact five_from_rows (i:=20) fivePath30x5 height (by omega)
    exact five_from_rows (i:=20) fivePath30x6 height (by omega)
  exact five_from_rows (i:=20) fivePath30x7 height (by omega)

private theorem packetFive31x0 :
    FiveData 21 [5,3,1] [6,4,3,2,2,2,1,1,1] 6 6 4 3 6 12 16 19 := by decide +kernel
private theorem packetFive31x1 :
    FiveData 21 [5,3,1,1] [5,4,3,2,2,2,1,1,1] 6 5 4 3 6 11 15 18 := by decide +kernel
private theorem packetFive31x2 :
    FiveData 21 [3,2,1,1] [5,4,4,3,3,2,1,1,1] 8 6 5 3 8 14 19 22 := by decide +kernel

theorem fiveAt31 {μ : YoungDiagram} (t : Tableau 31 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 21) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 31 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 16
  · exact five_transfer (i:=21) fiveAtom5_3_1x2_2_2_2_1 (by decide) packetFive31x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 4 ≥ 2 ∧ μ.rowLen 0 ≥ 8
  · exact five_transfer (i:=21) fiveAtom5_3_1_1x2_2_2_2_2 (by decide) packetFive31x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 10
  · exact five_transfer (i:=21) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive31x2 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 1 < 7
  · exact five_from_rows (i:=21) fivePath31x0 height (by omega)
  by_cases cut1 : μ.rowLen 2 < 7
  · exact five_from_rows (i:=21) fivePath31x1 height (by omega)
  by_cases cut2 : μ.rowLen 3 < 6
  · exact five_from_rows (i:=21) fivePath31x2 height (by omega)
  by_cases cut3 : μ.rowLen 3 < 7
  · exact five_from_rows (i:=21) fivePath31x3 height (by omega)
  exact five_from_rows (i:=21) fivePath31x4 height (by omega)

private theorem packetFive32x0 :
    FiveData 22 [5,3,1] [6,4,3,3,2,2,1,1,1] 6 6 4 4 6 12 16 20 := by decide +kernel
private theorem packetFive32x1 :
    FiveData 22 [5,3,1,1] [5,4,3,3,2,2,1,1,1] 6 5 4 4 6 11 15 19 := by decide +kernel
private theorem packetFive32x2 :
    FiveData 22 [3,2,1,1] [9,6,5,4,1] 9 6 5 4 9 15 20 24 := by decide +kernel
private theorem packetFive32x3 :
    FiveData 22 [4,2,1,1] [5,4,4,3,3,2,1,1,1] 8 6 5 3 8 14 19 22 := by decide +kernel

theorem fiveAt32 {μ : YoungDiagram} (t : Tableau 32 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 22) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 32 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 16
  · exact five_transfer (i:=22) fiveAtom5_3_1x2_2_2_2_1 (by decide) packetFive32x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 4 ≥ 2 ∧ μ.rowLen 0 ≥ 8
  · exact five_transfer (i:=22) fiveAtom5_3_1_1x2_2_2_2_2 (by decide) packetFive32x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 11
  · exact five_transfer (i:=22) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive32x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0 ≥ 10
  · exact five_transfer (i:=22) fiveAtom4_2_1_1x2_2_2_1_1 (by decide) packetFive32x3 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 2 < 7
  · exact five_from_rows (i:=22) fivePath32x0 height (by omega)
  by_cases cut1 : μ.rowLen 3 < 7
  · exact five_from_rows (i:=22) fivePath32x1 height (by omega)
  exact five_from_rows (i:=22) fivePath32x2 height (by omega)

private theorem packetFive33x0 :
    FiveData 23 [3,2,1] [6,5,4,3,3,2,2,1,1] 6 6 5 4 6 12 17 21 := by decide +kernel
private theorem packetFive33x1 :
    FiveData 23 [3,2,1,1] [9,7,5,3,2] 9 7 5 3 9 16 21 24 := by decide +kernel
private theorem packetFive33x2 :
    FiveData 23 [7,3,1] [6,5,3,2,2,1,1,1,1] 6 5 4 4 6 11 15 19 := by decide +kernel
private theorem packetFive33x3 :
    FiveData 23 [7,3,2] [6,4,3,2,2,1,1,1,1] 6 4 4 4 6 10 14 18 := by decide +kernel

theorem fiveAt33 {μ : YoungDiagram} (t : Tableau 33 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 23) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 33 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 1+1 ≤ μ.rowLen 0
  · exact five_transfer (i:=23) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive33x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 0 ≥ 11
  · exact five_transfer (i:=23) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive33x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 2+3 ≤ μ.rowLen 1 ∧ μ.rowLen 0 ≥ 10
  · exact five_transfer (i:=23) fiveAtom7_3_1x4_4_1_1_1 (by decide) packetFive33x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0 ≥ 9
  · exact five_transfer (i:=23) fiveAtom7_3_2x3_3_3_2_1 (by decide) packetFive33x3 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 4 ≥ 2 ∧ μ.rowLen 0 ≥ 9
  · exact five_transfer (i:=23) fiveAtom7_3_2x3_3_2_2_2 (by decide) packetFive33x3 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 8
  · by_cases cut1 : μ.rowLen 3 < 7
    · exact five_from_rows (i:=23) fivePath33x0 height (by omega)
    exact five_from_rows (i:=23) fivePath33x1 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 9
  · by_cases cut2 : μ.rowLen 2 < 8
    · by_cases cut3 : μ.rowLen 2 < 7
      · exact five_from_rows (i:=23) fivePath33x2 height (by omega)
      by_cases cut4 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=23) fivePath33x3 height (by omega)
      by_cases cut5 : μ.rowLen 3 < 7
      · exact five_from_rows (i:=23) fivePath33x4 height (by omega)
      exact five_from_rows (i:=23) fivePath33x5 height (by omega)
    by_cases cut3 : μ.rowLen 3 < 7
    · by_cases cut4 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=23) fivePath33x6 height (by omega)
      exact five_from_rows (i:=23) fivePath33x7 height (by omega)
    by_cases cut4 : μ.rowLen 3 < 8
    · exact five_from_rows (i:=23) fivePath33x8 height (by omega)
    exact five_from_rows (i:=23) fivePath33x9 height (by omega)
  by_cases cut2 : μ.rowLen 2 < 9
  · exact five_from_rows (i:=23) fivePath33x10 height (by omega)
  exact five_from_rows (i:=23) fivePath33x11 height (by omega)

private theorem packetFive34x0 :
    FiveData 24 [4,2,1] [6,5,4,3,3,2,2,1,1] 6 6 5 4 6 12 17 21 := by decide +kernel
private theorem packetFive34x1 :
    FiveData 24 [5,3,2,1] [5,4,3,3,2,2,2,1,1] 6 6 5 4 6 12 17 21 := by decide +kernel
private theorem packetFive34x2 :
    FiveData 24 [5,3,1] [6,5,3,3,2,2,2,1,1] 6 6 6 5 6 12 18 23 := by decide +kernel

theorem fiveAt34 {μ : YoungDiagram} (t : Tableau 34 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 24) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 34 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=24) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive34x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 1+2 ≤ μ.rowLen 0
  · exact five_transfer (i:=24) fiveAtom4_2_1x3_1_1_1_1 (by decide) packetFive34x0 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0+μ.rowLen 1 ≥ 18
  · exact five_transfer (i:=24) fiveAtom5_3_2_1x3_3_3_1_1 (by decide) packetFive34x1 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 31
  · exact five_transfer (i:=24) fiveAtom5_3_1x2_2_2_2_1 (by decide) packetFive34x2 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 0 ≥ 9
  · exact five_transfer (i:=24) fiveAtom5_3_2_1x3_2_2_2_2 (by decide) packetFive34x1 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 8
  · exact five_from_rows (i:=24) fivePath34x0 height (by omega)
  by_cases cut1 : μ.rowLen 1 < 8
  · by_cases cut2 : μ.rowLen 3 < 7
    · exact five_from_rows (i:=24) fivePath34x1 height (by omega)
    exact five_from_rows (i:=24) fivePath34x2 height (by omega)
  by_cases cut2 : μ.rowLen 3 < 6
  · exact five_from_rows (i:=24) fivePath34x3 height (by omega)
  exact five_from_rows (i:=24) fivePath34x4 height (by omega)

private theorem packetFive35x0 :
    FiveData 25 [3,2,1,1] [6,5,4,3,3,2,2,1,1,1] 6 6 5 4 6 12 17 21 := by decide +kernel
private theorem packetFive35x1 :
    FiveData 25 [3,2,2,1] [6,4,4,3,3,2,2,1,1,1] 8 6 6 4 8 14 20 24 := by decide +kernel
private theorem packetFive35x2 :
    FiveData 25 [3,2,1] [7,5,4,3,3,2,2,1,1,1] 7 6 5 4 7 13 18 22 := by decide +kernel
private theorem packetFive35x3 :
    FiveData 25 [7,3,1,1] [6,5,3,2,2,1,1,1,1,1] 6 5 5 4 6 11 16 20 := by decide +kernel

theorem fiveAt35 {μ : YoungDiagram} (t : Tableau 35 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 25) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 35 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=25) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive35x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 0 ≥ 10
  · exact five_transfer (i:=25) fiveAtom3_2_2_1x2_2_2_1_1 (by decide) packetFive35x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 0 ≥ 9
  · exact five_transfer (i:=25) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive35x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0 ≥ 9
  · exact five_transfer (i:=25) fiveAtom7_3_1_1x3_3_3_2_1 (by decide) packetFive35x3 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 8
  · exact five_from_rows (i:=25) fivePath35x0 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 9
  · by_cases cut2 : μ.rowLen 1 < 8
    · exact five_from_rows (i:=25) fivePath35x1 height (by omega)
    by_cases cut3 : μ.rowLen 3 < 7
    · exact five_from_rows (i:=25) fivePath35x2 height (by omega)
    by_cases cut4 : μ.rowLen 3 < 8
    · exact five_from_rows (i:=25) fivePath35x3 height (by omega)
    exact five_from_rows (i:=25) fivePath35x4 height (by omega)
  exact five_from_rows (i:=25) fivePath35x5 height (by omega)


#print axioms fiveAt35
end
end KiwiLean.S0047.FiniteCore
