import KiwiLean.S0047.FiniteFiveLowFirstPaths

/-! Verification of the signed packet inequalities for targets with five rows. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetFive23x0 :
    FiveData 13 [5,3,1] [4,3,2,2,1,1,1] 4 4 3 3 4 8 11 14 := by decide +kernel
private theorem packetFive23x1 :
    FiveData 13 [4,2,1] [4,3,3,2,2,1,1] 6 4 4 2 6 10 14 16 := by decide +kernel
private theorem packetFive23x2 :
    FiveData 13 [5,4,2] [4,2,2,1,1,1,1] 4 4 4 0 4 8 12 12 := by decide +kernel
private theorem packetFive23x3 :
    FiveData 13 [5,3,1,1] [3,3,2,2,1,1,1] 6 4 3 0 6 10 13 13 := by decide +kernel
private theorem packetFive23x4 :
    FiveData 13 [5,4,2,1] [3,2,2,1,1,1,1] 4 4 3 0 4 8 11 11 := by decide +kernel

theorem fiveAt23 {μ : YoungDiagram} (t : Tableau 23 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 13) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 23 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 22
  · exact five_transfer (i:=13) fiveAtom5_3_1x2_2_2_2_1 (by decide) packetFive23x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 22
  · exact five_transfer (i:=13) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive23x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 21
  · exact five_transfer (i:=13) fiveAtom5_4_2x3_3_3_1_1 (by decide) packetFive23x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0 ≥ 8 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 19
  · exact five_transfer (i:=13) fiveAtom5_3_1_1x2_2_2_2_2 (by decide) packetFive23x3 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 19
  · exact five_transfer (i:=13) fiveAtom5_4_2x3_2_2_2_2 (by decide) packetFive23x2 t height
      (by omega) (by omega)
  by_cases test5 : μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 19
  · exact five_transfer (i:=13) fiveAtom5_4_2_1x3_3_2_2_2 (by decide) packetFive23x4 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 7
  · by_cases cut1 : μ.rowLen 0 < 6
    · by_cases cut2 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=13) fivePath23x0 height (by omega)
      exact five_from_rows (i:=13) fivePath23x1 height (by omega)
    by_cases cut2 : μ.rowLen 1 < 6
    · by_cases cut3 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=13) fivePath23x2 height (by omega)
      by_cases cut4 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=13) fivePath23x3 height (by omega)
      exact five_from_rows (i:=13) fivePath23x4 height (by omega)
    by_cases cut3 : μ.rowLen 2 < 5
    · exact five_from_rows (i:=13) fivePath23x5 height (by omega)
    by_cases cut4 : μ.rowLen 2 < 6
    · by_cases cut5 : μ.rowLen 3 < 4
      · exact five_from_rows (i:=13) fivePath23x6 height (by omega)
      exact five_from_rows (i:=13) fivePath23x7 height (by omega)
    exact five_from_rows (i:=13) fivePath23x8 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 8
  · by_cases cut2 : μ.rowLen 1 < 6
    · by_cases cut3 : μ.rowLen 1 < 5
      · exact five_from_rows (i:=13) fivePath23x9 height (by omega)
      by_cases cut4 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=13) fivePath23x10 height (by omega)
      by_cases cut5 : μ.rowLen 3 < 4
      · exact five_from_rows (i:=13) fivePath23x11 height (by omega)
      exact five_from_rows (i:=13) fivePath23x12 height (by omega)
    by_cases cut3 : μ.rowLen 1 < 7
    · by_cases cut4 : μ.rowLen 2 < 5
      · by_cases cut5 : μ.rowLen 3 < 4
        · exact five_from_rows (i:=13) fivePath23x13 height (by omega)
        exact five_from_rows (i:=13) fivePath23x14 height (by omega)
      exact five_from_rows (i:=13) fivePath23x15 height (by omega)
    by_cases cut4 : μ.rowLen 2 < 4
    · exact five_from_rows (i:=13) fivePath23x16 height (by omega)
    exact five_from_rows (i:=13) fivePath23x17 height (by omega)
  by_cases cut2 : μ.rowLen 0 < 9
  · by_cases cut3 : μ.rowLen 1 < 5
    · exact five_from_rows (i:=13) fivePath23x18 height (by omega)
    by_cases cut4 : μ.rowLen 1 < 6
    · by_cases cut5 : μ.rowLen 2 < 5
      · by_cases cut6 : μ.rowLen 3 < 4
        · exact five_from_rows (i:=13) fivePath23x19 height (by omega)
        exact five_from_rows (i:=13) fivePath23x20 height (by omega)
      exact five_from_rows (i:=13) fivePath23x21 height (by omega)
    by_cases cut5 : μ.rowLen 1 < 7
    · by_cases cut6 : μ.rowLen 2 < 4
      · exact five_from_rows (i:=13) fivePath23x22 height (by omega)
      exact five_from_rows (i:=13) fivePath23x23 height (by omega)
    exact five_from_rows (i:=13) fivePath23x24 height (by omega)
  by_cases cut3 : μ.rowLen 0 < 10
  · by_cases cut4 : μ.rowLen 1 < 5
    · by_cases cut5 : μ.rowLen 3 < 4
      · exact five_from_rows (i:=13) fivePath23x25 height (by omega)
      exact five_from_rows (i:=13) fivePath23x26 height (by omega)
    by_cases cut5 : μ.rowLen 1 < 6
    · by_cases cut6 : μ.rowLen 2 < 4
      · exact five_from_rows (i:=13) fivePath23x27 height (by omega)
      exact five_from_rows (i:=13) fivePath23x28 height (by omega)
    exact five_from_rows (i:=13) fivePath23x29 height (by omega)
  exact five_from_rows (i:=13) fivePath23x30 height (by omega)

private theorem packetFive24x0 :
    FiveData 14 [4,2,1] [7,5,4,1] 7 5 4 1 7 12 16 17 := by decide +kernel
private theorem packetFive24x1 :
    FiveData 14 [5,4,2,1] [3,2,2,2,1,1,1] 6 3 3 0 6 9 12 12 := by decide +kernel
private theorem packetFive24x2 :
    FiveData 14 [7,4,1] [4,3,2,2,1] 4 4 3 1 4 8 11 12 := by decide +kernel
private theorem packetFive24x3 :
    FiveData 14 [5,4,1] [4,3,2,2,1,1,1] 4 4 3 3 4 8 11 14 := by decide +kernel

theorem fiveAt24 {μ : YoungDiagram} (t : Tableau 24 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 14) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 24 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 0 ≥ 9 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 21
  · exact five_transfer (i:=14) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive24x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 4 ≥ 2 ∧ μ.rowLen 0 ≥ 9
  · exact five_transfer (i:=14) fiveAtom5_4_2_1x3_3_2_2_2 (by decide) packetFive24x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 21
  · exact five_transfer (i:=14) fiveAtom7_4_1x4_3_3_1_1 (by decide) packetFive24x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 23
  · exact five_transfer (i:=14) fiveAtom5_4_1x3_2_2_2_1 (by decide) packetFive24x3 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 23
  · exact five_transfer (i:=14) fiveAtom5_4_1x3_3_2_1_1 (by decide) packetFive24x3 t height
      (by omega) (by omega)
  by_cases test5 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 20
  · exact five_transfer (i:=14) fiveAtom7_4_1x3_3_3_2_1 (by decide) packetFive24x2 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 7
  · by_cases cut1 : μ.rowLen 0 < 6
    · exact five_from_rows (i:=14) fivePath24x0 height (by omega)
    by_cases cut2 : μ.rowLen 1 < 6
    · by_cases cut3 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=14) fivePath24x1 height (by omega)
      exact five_from_rows (i:=14) fivePath24x2 height (by omega)
    by_cases cut3 : μ.rowLen 2 < 6
    · by_cases cut4 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=14) fivePath24x3 height (by omega)
      by_cases cut5 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=14) fivePath24x4 height (by omega)
      exact five_from_rows (i:=14) fivePath24x5 height (by omega)
    by_cases cut4 : μ.rowLen 3 < 4
    · exact five_from_rows (i:=14) fivePath24x6 height (by omega)
    by_cases cut5 : μ.rowLen 3 < 5
    · exact five_from_rows (i:=14) fivePath24x7 height (by omega)
    exact five_from_rows (i:=14) fivePath24x8 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 8
  · by_cases cut2 : μ.rowLen 1 < 7
    · by_cases cut3 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=14) fivePath24x9 height (by omega)
      by_cases cut4 : μ.rowLen 2 < 6
      · by_cases cut5 : μ.rowLen 3 < 4
        · exact five_from_rows (i:=14) fivePath24x10 height (by omega)
        exact five_from_rows (i:=14) fivePath24x11 height (by omega)
      exact five_from_rows (i:=14) fivePath24x12 height (by omega)
    by_cases cut3 : μ.rowLen 2 < 5
    · by_cases cut4 : μ.rowLen 3 < 4
      · exact five_from_rows (i:=14) fivePath24x13 height (by omega)
      exact five_from_rows (i:=14) fivePath24x14 height (by omega)
    by_cases cut4 : μ.rowLen 2 < 6
    · exact five_from_rows (i:=14) fivePath24x15 height (by omega)
    exact five_from_rows (i:=14) fivePath24x16 height (by omega)
  by_cases cut2 : μ.rowLen 1 < 8
  · by_cases cut3 : μ.rowLen 2 < 4
    · exact five_from_rows (i:=14) fivePath24x17 height (by omega)
    by_cases cut4 : μ.rowLen 2 < 5
    · exact five_from_rows (i:=14) fivePath24x18 height (by omega)
    exact five_from_rows (i:=14) fivePath24x19 height (by omega)
  by_cases cut3 : μ.rowLen 2 < 4
  · exact five_from_rows (i:=14) fivePath24x20 height (by omega)
  exact five_from_rows (i:=14) fivePath24x21 height (by omega)

private theorem packetFive25x0 :
    FiveData 15 [5,3,1,1] [4,3,2,2,1,1,1,1] 4 4 4 3 4 8 12 15 := by decide +kernel
private theorem packetFive25x1 :
    FiveData 15 [5,3,1] [5,3,2,2,1,1,1,1] 5 4 4 3 5 9 13 16 := by decide +kernel
private theorem packetFive25x2 :
    FiveData 15 [4,2,1] [5,3,3,2,2,1,1,1] 6 5 4 3 6 11 15 18 := by decide +kernel

theorem fiveAt25 {μ : YoungDiagram} (t : Tableau 25 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 15) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 25 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 4 ≥ 2 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 23
  · exact five_transfer (i:=15) fiveAtom5_3_1_1x2_2_2_2_2 (by decide) packetFive25x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 19
  · exact five_transfer (i:=15) fiveAtom5_3_1x2_2_2_2_1 (by decide) packetFive25x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 20
  · exact five_transfer (i:=15) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive25x2 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 7
  · by_cases cut1 : μ.rowLen 0 < 6
    · exact five_from_rows (i:=15) fivePath25x0 height (by omega)
    by_cases cut2 : μ.rowLen 1 < 6
    · exact five_from_rows (i:=15) fivePath25x1 height (by omega)
    by_cases cut3 : μ.rowLen 2 < 6
    · by_cases cut4 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=15) fivePath25x2 height (by omega)
      exact five_from_rows (i:=15) fivePath25x3 height (by omega)
    by_cases cut4 : μ.rowLen 3 < 6
    · exact five_from_rows (i:=15) fivePath25x4 height (by omega)
    exact five_from_rows (i:=15) fivePath25x5 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 8
  · by_cases cut2 : μ.rowLen 1 < 7
    · by_cases cut3 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=15) fivePath25x6 height (by omega)
      by_cases cut4 : μ.rowLen 2 < 6
      · exact five_from_rows (i:=15) fivePath25x7 height (by omega)
      exact five_from_rows (i:=15) fivePath25x8 height (by omega)
    by_cases cut3 : μ.rowLen 2 < 5
    · exact five_from_rows (i:=15) fivePath25x9 height (by omega)
    exact five_from_rows (i:=15) fivePath25x10 height (by omega)
  by_cases cut2 : μ.rowLen 1 < 8
  · exact five_from_rows (i:=15) fivePath25x11 height (by omega)
  exact five_from_rows (i:=15) fivePath25x12 height (by omega)

private theorem packetFive26x0 :
    FiveData 16 [6,4,2] [4,3,2,2,1,1,1] 4 4 3 3 4 8 11 14 := by decide +kernel
private theorem packetFive26x1 :
    FiveData 16 [4,2,1] [7,6,4,2] 7 6 4 2 7 13 17 19 := by decide +kernel

theorem fiveAt26 {μ : YoungDiagram} (t : Tableau 26 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 16) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 26 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 4 ≥ 2 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 24
  · exact five_transfer (i:=16) fiveAtom6_4_2x3_3_2_2_2 (by decide) packetFive26x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 17 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 22
  · exact five_transfer (i:=16) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive26x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 10 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 22
  · exact five_transfer (i:=16) fiveAtom4_2_1x3_1_1_1_1 (by decide) packetFive26x1 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 25
  · exact five_transfer (i:=16) fiveAtom6_4_2x3_3_3_2_1 (by decide) packetFive26x0 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 25
  · exact five_transfer (i:=16) fiveAtom6_4_2x4_3_2_2_1 (by decide) packetFive26x0 t height
      (by omega) (by omega)
  by_cases test5 : μ.rowLen 1+2 ≤ μ.rowLen 0 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 24
  · exact five_transfer (i:=16) fiveAtom6_4_2x4_2_2_2_2 (by decide) packetFive26x0 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 8
  · by_cases cut1 : μ.rowLen 0 < 7
    · by_cases cut2 : μ.rowLen 1 < 6
      · exact five_from_rows (i:=16) fivePath26x0 height (by omega)
      by_cases cut3 : μ.rowLen 2 < 6
      · exact five_from_rows (i:=16) fivePath26x1 height (by omega)
      by_cases cut4 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=16) fivePath26x2 height (by omega)
      by_cases cut5 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=16) fivePath26x3 height (by omega)
      exact five_from_rows (i:=16) fivePath26x4 height (by omega)
    by_cases cut2 : μ.rowLen 1 < 6
    · exact five_from_rows (i:=16) fivePath26x5 height (by omega)
    by_cases cut3 : μ.rowLen 1 < 7
    · by_cases cut4 : μ.rowLen 2 < 6
      · by_cases cut5 : μ.rowLen 3 < 5
        · exact five_from_rows (i:=16) fivePath26x6 height (by omega)
        exact five_from_rows (i:=16) fivePath26x7 height (by omega)
      by_cases cut5 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=16) fivePath26x8 height (by omega)
      by_cases cut6 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=16) fivePath26x9 height (by omega)
      exact five_from_rows (i:=16) fivePath26x10 height (by omega)
    by_cases cut4 : μ.rowLen 2 < 6
    · by_cases cut5 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=16) fivePath26x11 height (by omega)
      exact five_from_rows (i:=16) fivePath26x12 height (by omega)
    by_cases cut5 : μ.rowLen 2 < 7
    · exact five_from_rows (i:=16) fivePath26x13 height (by omega)
    exact five_from_rows (i:=16) fivePath26x14 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 9
  · by_cases cut2 : μ.rowLen 1 < 7
    · by_cases cut3 : μ.rowLen 1 < 6
      · by_cases cut4 : μ.rowLen 3 < 5
        · exact five_from_rows (i:=16) fivePath26x15 height (by omega)
        exact five_from_rows (i:=16) fivePath26x16 height (by omega)
      by_cases cut4 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=16) fivePath26x17 height (by omega)
      by_cases cut5 : μ.rowLen 2 < 6
      · exact five_from_rows (i:=16) fivePath26x18 height (by omega)
      exact five_from_rows (i:=16) fivePath26x19 height (by omega)
    by_cases cut3 : μ.rowLen 1 < 8
    · by_cases cut4 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=16) fivePath26x20 height (by omega)
      by_cases cut5 : μ.rowLen 2 < 7
      · exact five_from_rows (i:=16) fivePath26x21 height (by omega)
      exact five_from_rows (i:=16) fivePath26x22 height (by omega)
    by_cases cut4 : μ.rowLen 2 < 8
    · exact five_from_rows (i:=16) fivePath26x23 height (by omega)
    exact five_from_rows (i:=16) fivePath26x24 height (by omega)
  by_cases cut2 : μ.rowLen 0 < 10
  · by_cases cut3 : μ.rowLen 1 < 7
    · by_cases cut4 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=16) fivePath26x25 height (by omega)
      exact five_from_rows (i:=16) fivePath26x26 height (by omega)
    by_cases cut4 : μ.rowLen 1 < 8
    · exact five_from_rows (i:=16) fivePath26x27 height (by omega)
    exact five_from_rows (i:=16) fivePath26x28 height (by omega)
  exact five_from_rows (i:=16) fivePath26x29 height (by omega)


#print axioms fiveAt26
end
end KiwiLean.S0047.FiniteCore
