import KiwiLean.S0047.FiniteFiveLowLastPaths

/-! Verification of the signed packet inequalities for targets with five rows. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetFive37x0 :
    FiveData 27 [3,2,1] [10,7,6,3,3,1,1] 10 7 6 6 10 17 23 29 := by decide +kernel
private theorem packetFive37x1 :
    FiveData 27 [3,2,1,1] [10,7,6,3,3,1] 10 7 6 6 10 17 23 29 := by decide +kernel
private theorem packetFive37x2 :
    FiveData 27 [7,3,1,1] [6,5,4,2,2,2,1,1,1,1] 6 6 5 4 6 12 17 21 := by decide +kernel
private theorem packetFive37x3 :
    FiveData 27 [6,3,1,1] [6,5,4,2,2,2,2,1,1,1] 8 6 5 4 8 14 19 23 := by decide +kernel

theorem fiveAt37 {μ : YoungDiagram} (t : Tableau 37 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 27) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 37 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 0 ≥ 12 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 34
  · exact five_transfer (i:=27) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive37x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 0 ≥ 12 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 35
  · exact five_transfer (i:=27) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive37x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 4 ≥ 2 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 18
  · exact five_transfer (i:=27) fiveAtom7_3_1_1x3_3_2_2_2 (by decide) packetFive37x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0 ≥ 11
  · exact five_transfer (i:=27) fiveAtom6_3_1_1x3_3_2_2_1 (by decide) packetFive37x3 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 0 ≥ 11 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 20
  · exact five_transfer (i:=27) fiveAtom6_3_1_1x3_3_3_1_1 (by decide) packetFive37x3 t height
      (by omega) (by omega)
  by_cases test5 : μ.rowLen 1+2 ≤ μ.rowLen 0 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 18
  · exact five_transfer (i:=27) fiveAtom7_3_1_1x4_2_2_2_2 (by decide) packetFive37x2 t height
      (by omega) (by omega)
  by_cases test6 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 18
  · exact five_transfer (i:=27) fiveAtom7_3_1_1x3_3_3_2_1 (by decide) packetFive37x2 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 9
  · by_cases cut1 : μ.rowLen 2 < 8
    · exact five_from_rows (i:=27) fivePath37x0 height (by omega)
    by_cases cut2 : μ.rowLen 3 < 8
    · exact five_from_rows (i:=27) fivePath37x1 height (by omega)
    exact five_from_rows (i:=27) fivePath37x2 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 10
  · by_cases cut2 : μ.rowLen 1 < 8
    · exact five_from_rows (i:=27) fivePath37x3 height (by omega)
    by_cases cut3 : μ.rowLen 1 < 9
    · by_cases cut4 : μ.rowLen 2 < 8
      · exact five_from_rows (i:=27) fivePath37x4 height (by omega)
      by_cases cut5 : μ.rowLen 3 < 7
      · exact five_from_rows (i:=27) fivePath37x5 height (by omega)
      by_cases cut6 : μ.rowLen 3 < 8
      · exact five_from_rows (i:=27) fivePath37x6 height (by omega)
      exact five_from_rows (i:=27) fivePath37x7 height (by omega)
    by_cases cut4 : μ.rowLen 3 < 9
    · exact five_from_rows (i:=27) fivePath37x8 height (by omega)
    exact five_from_rows (i:=27) fivePath37x9 height (by omega)
  by_cases cut2 : μ.rowLen 1 < 10
  · exact five_from_rows (i:=27) fivePath37x10 height (by omega)
  exact five_from_rows (i:=27) fivePath37x11 height (by omega)

private theorem packetFive38x0 :
    FiveData 28 [6,4,1] [6,5,4,3,3,2,2,1,1] 6 6 5 4 6 12 17 21 := by decide +kernel
private theorem packetFive38x1 :
    FiveData 28 [3,2,1,1] [9,7,6,5,4] 9 7 6 5 9 16 22 27 := by decide +kernel
private theorem packetFive38x2 :
    FiveData 28 [3,2,1] [9,7,6,5,4,1] 9 7 6 5 9 16 22 27 := by decide +kernel
private theorem packetFive38x3 :
    FiveData 28 [5,3,1] [6,5,4,4,3,3,2,1,1] 8 6 6 5 8 14 20 25 := by decide +kernel
private theorem packetFive38x4 :
    FiveData 28 [6,5,1] [6,5,4,3,2,2,2,1,1] 6 6 5 4 6 12 17 21 := by decide +kernel

theorem fiveAt38 {μ : YoungDiagram} (t : Tableau 38 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+8) :
    Both (finiteSource 28) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 38 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact five_transfer (i:=28) fiveAtom6_4_1x3_3_3_1_1 (by decide) packetFive38x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 1+2 ≤ μ.rowLen 0 ∧ μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=28) fiveAtom6_4_1x4_2_2_2_1 (by decide) packetFive38x0 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 11 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 27
  · exact five_transfer (i:=28) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive38x1 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0 ≥ 11
  · exact five_transfer (i:=28) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive38x2 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0 ≥ 10
  · exact five_transfer (i:=28) fiveAtom5_3_1x2_2_2_2_1 (by decide) packetFive38x3 t height
      (by omega) (by omega)
  by_cases test5 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 18
  · exact five_transfer (i:=28) fiveAtom6_5_1x3_3_2_2_2 (by decide) packetFive38x4 t height
      (by omega) (by omega)
  by_cases test6 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 18
  · exact five_transfer (i:=28) fiveAtom6_5_1x3_3_3_2_1 (by decide) packetFive38x4 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 9
  · by_cases cut1 : μ.rowLen 3 < 8
    · exact five_from_rows (i:=28) fivePath38x0 height (by omega)
    exact five_from_rows (i:=28) fivePath38x1 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 10
  · by_cases cut2 : μ.rowLen 1 < 9
    · by_cases cut3 : μ.rowLen 2 < 8
      · exact five_from_rows (i:=28) fivePath38x2 height (by omega)
      by_cases cut4 : μ.rowLen 3 < 8
      · exact five_from_rows (i:=28) fivePath38x3 height (by omega)
      exact five_from_rows (i:=28) fivePath38x4 height (by omega)
    exact five_from_rows (i:=28) fivePath38x5 height (by omega)
  exact five_from_rows (i:=28) fivePath38x6 height (by omega)

private theorem packetFive39x0 :
    FiveData 29 [6,5,1] [6,5,4,3,3,2,2,1,1] 6 6 5 4 6 12 17 21 := by decide +kernel
private theorem packetFive39x1 :
    FiveData 29 [3,2,1,1] [9,7,6,5,5] 10 9 7 6 10 19 26 32 := by decide +kernel
private theorem packetFive39x2 :
    FiveData 29 [5,2,1,1] [9,7,6,5,3] 9 7 6 5 9 16 22 27 := by decide +kernel
private theorem packetFive39x3 :
    FiveData 29 [5,3,1,1] [9,7,6,5,2] 9 7 6 5 9 16 22 27 := by decide +kernel

theorem fiveAt39 {μ : YoungDiagram} (t : Tableau 39 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+9) :
    Both (finiteSource 29) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 39 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 4 ≥ 2
  · exact five_transfer (i:=29) fiveAtom6_5_1x3_3_2_2_2 (by decide) packetFive39x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 23
  · exact five_transfer (i:=29) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive39x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=29) fiveAtom6_5_1x3_3_3_2_1 (by decide) packetFive39x0 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact five_transfer (i:=29) fiveAtom6_5_1x4_3_3_1_1 (by decide) packetFive39x0 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 1+3 ≤ μ.rowLen 0 ∧ μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=29) fiveAtom6_5_1x5_2_2_2_1 (by decide) packetFive39x0 t height
      (by omega) (by omega)
  by_cases test5 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0 ≥ 11
  · exact five_transfer (i:=29) fiveAtom5_2_1_1x2_2_2_2_1 (by decide) packetFive39x2 t height
      (by omega) (by omega)
  by_cases test6 : μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=29) fiveAtom6_5_1x6_2_2_1_1 (by decide) packetFive39x0 t height
      (by omega) (by omega)
  by_cases test7 : μ.rowLen 4 ≥ 2 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 20
  · exact five_transfer (i:=29) fiveAtom5_3_1_1x2_2_2_2_2 (by decide) packetFive39x3 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 9
  · exact five_from_rows (i:=29) fivePath39x0 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 10
  · by_cases cut2 : μ.rowLen 1 < 9
    · by_cases cut3 : μ.rowLen 3 < 8
      · exact five_from_rows (i:=29) fivePath39x1 height (by omega)
      exact five_from_rows (i:=29) fivePath39x2 height (by omega)
    by_cases cut3 : μ.rowLen 3 < 9
    · exact five_from_rows (i:=29) fivePath39x3 height (by omega)
    exact five_from_rows (i:=29) fivePath39x4 height (by omega)
  by_cases cut2 : μ.rowLen 0 < 11
  · by_cases cut3 : μ.rowLen 1 < 9
    · exact five_from_rows (i:=29) fivePath39x5 height (by omega)
    by_cases cut4 : μ.rowLen 1 < 10
    · exact five_from_rows (i:=29) fivePath39x6 height (by omega)
    exact five_from_rows (i:=29) fivePath39x7 height (by omega)
  exact five_from_rows (i:=29) fivePath39x8 height (by omega)

private theorem packetFive40x0 :
    FiveData 30 [5,3,1] [7,5,4,4,3,3,2,1,1,1] 8 7 6 5 8 15 21 26 := by decide +kernel
private theorem packetFive40x1 :
    FiveData 30 [3,2,1,1] [10,7,6,5,4,1] 10 7 6 5 10 17 23 28 := by decide +kernel
private theorem packetFive40x2 :
    FiveData 30 [5,3,1,1] [6,5,4,4,3,3,2,1,1,1] 8 6 6 5 8 14 20 25 := by decide +kernel
private theorem packetFive40x3 :
    FiveData 30 [6,4,1,1] [6,5,4,3,3,2,2,1,1,1] 6 6 5 4 6 12 17 21 := by decide +kernel

theorem fiveAt40 {μ : YoungDiagram} (t : Tableau 40 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 30) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 40 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0 ≥ 10
  · exact five_transfer (i:=30) fiveAtom5_3_1x2_2_2_2_1 (by decide) packetFive40x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=30) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive40x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 10
  · exact five_transfer (i:=30) fiveAtom5_3_1_1x2_2_2_2_2 (by decide) packetFive40x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=30) fiveAtom6_4_1_1x3_3_2_2_2 (by decide) packetFive40x3 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact five_transfer (i:=30) fiveAtom6_4_1_1x3_3_3_2_1 (by decide) packetFive40x3 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 9
  · exact five_from_rows (i:=30) fivePath40x0 height (by omega)
  by_cases cut1 : μ.rowLen 1 < 9
  · exact five_from_rows (i:=30) fivePath40x1 height (by omega)
  exact five_from_rows (i:=30) fivePath40x2 height (by omega)

private theorem packetFive41x0 :
    FiveData 31 [5,2,1,1] [10,7,6,5,3,1] 10 7 6 5 10 17 23 28 := by decide +kernel
private theorem packetFive41x1 :
    FiveData 31 [6,5,1] [7,5,4,3,3,2,2,1,1,1] 7 6 5 4 7 13 18 22 := by decide +kernel
private theorem packetFive41x2 :
    FiveData 31 [3,2,1,1] [10,7,6,5,5,1] 10 10 7 6 10 20 27 33 := by decide +kernel
private theorem packetFive41x3 :
    FiveData 31 [5,3,1,1,1] [10,7,6,5,2] 10 7 6 5 10 17 23 28 := by decide +kernel

theorem fiveAt41 {μ : YoungDiagram} (t : Tableau 41 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 31) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 41 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=31) fiveAtom5_2_1_1x2_2_2_2_1 (by decide) packetFive41x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 4 ≥ 2 ∧ μ.rowLen 0 ≥ 10
  · exact five_transfer (i:=31) fiveAtom6_5_1x3_3_2_2_2 (by decide) packetFive41x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=31) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive41x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0 ≥ 13
  · exact five_transfer (i:=31) fiveAtom5_3_1_1_1x3_3_3_1_1 (by decide) packetFive41x3 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0 ≥ 10
  · exact five_transfer (i:=31) fiveAtom6_5_1x3_3_3_2_1 (by decide) packetFive41x1 t height
      (by omega) (by omega)
  by_cases test5 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact five_transfer (i:=31) fiveAtom6_5_1x4_3_3_1_1 (by decide) packetFive41x1 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 10
  · by_cases cut1 : μ.rowLen 1 < 9
    · exact five_from_rows (i:=31) fivePath41x0 height (by omega)
    by_cases cut2 : μ.rowLen 2 < 9
    · exact five_from_rows (i:=31) fivePath41x1 height (by omega)
    by_cases cut3 : μ.rowLen 3 < 8
    · exact five_from_rows (i:=31) fivePath41x2 height (by omega)
    by_cases cut4 : μ.rowLen 3 < 9
    · exact five_from_rows (i:=31) fivePath41x3 height (by omega)
    exact five_from_rows (i:=31) fivePath41x4 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 11
  · by_cases cut2 : μ.rowLen 1 < 10
    · exact five_from_rows (i:=31) fivePath41x5 height (by omega)
    exact five_from_rows (i:=31) fivePath41x6 height (by omega)
  by_cases cut2 : μ.rowLen 2 < 11
  · exact five_from_rows (i:=31) fivePath41x7 height (by omega)
  exact five_from_rows (i:=31) fivePath41x8 height (by omega)

private theorem packetFive42x0 :
    FiveData 32 [6,4,1] [7,6,4,3,3,2,2,2,1,1] 7 6 6 6 7 13 19 25 := by decide +kernel
private theorem packetFive42x1 :
    FiveData 32 [4,2,1] [7,6,5,4,4,3,2,2,1,1] 8 7 6 5 8 15 21 26 := by decide +kernel
private theorem packetFive42x2 :
    FiveData 32 [5,3,1] [7,6,4,4,3,3,2,2,1,1] 8 7 6 6 8 15 21 27 := by decide +kernel

theorem fiveAt42 {μ : YoungDiagram} (t : Tableau 42 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 32) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 42 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact five_transfer (i:=32) fiveAtom6_4_1x3_3_3_1_1 (by decide) packetFive42x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0 ≥ 10
  · exact five_transfer (i:=32) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive42x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0+μ.rowLen 1 ≥ 19
  · exact five_transfer (i:=32) fiveAtom5_3_1x2_2_2_2_1 (by decide) packetFive42x2 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 10
  · by_cases cut1 : μ.rowLen 2 < 9
    · exact five_from_rows (i:=32) fivePath42x0 height (by omega)
    by_cases cut2 : μ.rowLen 3 < 9
    · exact five_from_rows (i:=32) fivePath42x1 height (by omega)
    exact five_from_rows (i:=32) fivePath42x2 height (by omega)
  exact five_from_rows (i:=32) fivePath42x3 height (by omega)

private theorem packetFive43x0 :
    FiveData 33 [6,5,1] [7,6,4,3,3,2,2,2,1,1] 7 6 6 6 7 13 19 25 := by decide +kernel
private theorem packetFive43x1 :
    FiveData 33 [3,2,1,1] [10,8,6,5,5,2] 10 10 8 6 10 20 28 34 := by decide +kernel
private theorem packetFive43x2 :
    FiveData 33 [5,2,1] [7,6,5,4,4,3,2,2,1,1] 8 7 6 5 8 15 21 26 := by decide +kernel
private theorem packetFive43x3 :
    FiveData 33 [5,2,1,1] [10,8,6,5,3,2] 10 8 6 5 10 18 24 29 := by decide +kernel
private theorem packetFive43x4 :
    FiveData 33 [5,3,1,1] [10,8,6,5,2,2] 10 8 6 5 10 18 24 29 := by decide +kernel

theorem fiveAt43 {μ : YoungDiagram} (t : Tableau 43 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 33) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 43 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 4 ≥ 2
  · exact five_transfer (i:=33) fiveAtom6_5_1x3_3_2_2_2 (by decide) packetFive43x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=33) fiveAtom6_5_1x3_3_3_2_1 (by decide) packetFive43x0 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=33) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive43x1 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact five_transfer (i:=33) fiveAtom6_5_1x4_3_3_1_1 (by decide) packetFive43x0 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 1+3 ≤ μ.rowLen 0 ∧ μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=33) fiveAtom5_2_1x4_1_1_1_1 (by decide) packetFive43x2 t height
      (by omega) (by omega)
  by_cases test5 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=33) fiveAtom5_2_1_1x2_2_2_2_1 (by decide) packetFive43x3 t height
      (by omega) (by omega)
  by_cases test6 : μ.rowLen 0 ≥ 12
  · exact five_transfer (i:=33) fiveAtom5_3_1_1x2_2_2_2_2 (by decide) packetFive43x4 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 11
  · by_cases cut1 : μ.rowLen 0 < 10
    · by_cases cut2 : μ.rowLen 3 < 9
      · exact five_from_rows (i:=33) fivePath43x0 height (by omega)
      exact five_from_rows (i:=33) fivePath43x1 height (by omega)
    by_cases cut2 : μ.rowLen 1 < 10
    · exact five_from_rows (i:=33) fivePath43x2 height (by omega)
    exact five_from_rows (i:=33) fivePath43x3 height (by omega)
  by_cases cut1 : μ.rowLen 1 < 10
  · by_cases cut2 : μ.rowLen 1 < 9
    · exact five_from_rows (i:=33) fivePath43x4 height (by omega)
    exact five_from_rows (i:=33) fivePath43x5 height (by omega)
  by_cases cut2 : μ.rowLen 1 < 11
  · exact five_from_rows (i:=33) fivePath43x6 height (by omega)
  by_cases cut3 : μ.rowLen 2 < 11
  · exact five_from_rows (i:=33) fivePath43x7 height (by omega)
  exact five_from_rows (i:=33) fivePath43x8 height (by omega)


#print axioms fiveAt43
end
end KiwiLean.S0047.FiniteCore
