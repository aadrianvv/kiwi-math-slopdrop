import KiwiLean.S0047.FiniteFivePaths

/-! Verification of the signed packet inequalities for targets with five rows. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetFive60x0 :
    FiveData 50 [3,2,1,1] [12,9,8,7,6,6,4,1] 12 12 9 8 12 24 33 41 := by decide +kernel
private theorem packetFive60x1 :
    FiveData 50 [3,2,1] [12,9,8,7,6,6,4,1,1] 12 12 9 8 12 24 33 41 := by decide +kernel
private theorem packetFive60x2 :
    FiveData 50 [4,2,1,1] [12,9,8,7,6,6,3,1] 12 12 9 8 12 24 33 41 := by decide +kernel
private theorem packetFive60x3 :
    FiveData 50 [4,2,1,1,1] [12,9,8,7,6,6,3] 12 12 9 8 12 24 33 41 := by decide +kernel

theorem fiveAt60 {μ : YoungDiagram} (t : Tableau 60 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+11) :
    Both (finiteSource 50) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 60 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 28
  · exact five_transfer (i:=50) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive60x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 27
  · exact five_transfer (i:=50) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive60x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 28
  · exact five_transfer (i:=50) fiveAtom4_2_1_1x2_2_2_1_1 (by decide) packetFive60x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0+μ.rowLen 1 ≥ 28
  · exact five_transfer (i:=50) fiveAtom4_2_1_1_1x2_2_2_2_1 (by decide) packetFive60x3 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 13
  · exact five_from_rows (i:=50) fivePath60x0 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 14
  · by_cases cut2 : μ.rowLen 1 < 13
    · exact five_from_rows (i:=50) fivePath60x1 height (by omega)
    by_cases cut3 : μ.rowLen 2 < 13
    · by_cases cut4 : μ.rowLen 3 < 12
      · exact five_from_rows (i:=50) fivePath60x2 height (by omega)
      exact five_from_rows (i:=50) fivePath60x3 height (by omega)
    by_cases cut4 : μ.rowLen 3 < 12
    · exact five_from_rows (i:=50) fivePath60x4 height (by omega)
    by_cases cut5 : μ.rowLen 3 < 13
    · exact five_from_rows (i:=50) fivePath60x5 height (by omega)
    exact five_from_rows (i:=50) fivePath60x6 height (by omega)
  by_cases cut2 : μ.rowLen 3 < 12
  · exact five_from_rows (i:=50) fivePath60x7 height (by omega)
  exact five_from_rows (i:=50) fivePath60x8 height (by omega)

private theorem packetFive61x0 :
    FiveData 51 [6,4,1] [9,8,6,5,5,4,4,3,2,2,1,1] 10 9 8 8 10 19 27 35 := by decide +kernel
private theorem packetFive61x1 :
    FiveData 51 [3,2,1,1] [12,10,8,7,6,5,4,2] 12 10 8 7 12 22 30 37 := by decide +kernel
private theorem packetFive61x2 :
    FiveData 51 [3,2,2,1,1] [12,10,8,7,6,5,4] 12 10 8 7 12 22 30 37 := by decide +kernel
private theorem packetFive61x3 :
    FiveData 51 [3,2,1] [12,10,8,7,6,5,4,2,1] 12 10 8 7 12 22 30 37 := by decide +kernel
private theorem packetFive61x4 :
    FiveData 51 [6,4,2] [9,7,6,5,5,4,4,3,2,2,1,1] 10 9 8 7 10 19 27 34 := by decide +kernel

theorem fiveAt61 {μ : YoungDiagram} (t : Tableau 61 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+10) :
    Both (finiteSource 51) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 61 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact five_transfer (i:=51) fiveAtom6_4_1x3_3_3_1_1 (by decide) packetFive61x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0 ≥ 14
  · exact five_transfer (i:=51) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive61x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=51) fiveAtom6_4_1x3_3_2_2_1 (by decide) packetFive61x0 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 4+1 ≤ μ.rowLen 3 ∧ μ.rowLen 0 ≥ 14
  · exact five_transfer (i:=51) fiveAtom3_2_2_1_1x2_2_2_2_1 (by decide) packetFive61x2 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 0 ≥ 14
  · exact five_transfer (i:=51) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive61x3 t height
      (by omega) (by omega)
  by_cases test5 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact five_transfer (i:=51) fiveAtom6_4_2x3_3_3_2_1 (by decide) packetFive61x4 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 1 < 13
  · exact five_from_rows (i:=51) fivePath61x0 height (by omega)
  exact five_from_rows (i:=51) fivePath61x1 height (by omega)

private theorem packetFive62x0 :
    FiveData 52 [3,2,1,1] [12,10,8,7,6,6,4,2] 12 12 10 8 12 24 34 42 := by decide +kernel
private theorem packetFive62x1 :
    FiveData 52 [3,2,1] [12,10,8,7,6,6,4,2,1] 12 12 10 8 12 24 34 42 := by decide +kernel
private theorem packetFive62x2 :
    FiveData 52 [3,2,2,1] [12,10,8,7,6,6,4,1] 12 12 10 8 12 24 34 42 := by decide +kernel
private theorem packetFive62x3 :
    FiveData 52 [3,2,2,1,1] [12,10,8,7,6,6,4] 12 12 10 8 12 24 34 42 := by decide +kernel

theorem fiveAt62 {μ : YoungDiagram} (t : Tableau 62 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+11) :
    Both (finiteSource 52) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 62 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 28
  · exact five_transfer (i:=52) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive62x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 27
  · exact five_transfer (i:=52) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive62x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 0 ≥ 14
  · exact five_transfer (i:=52) fiveAtom3_2_2_1x2_2_2_1_1 (by decide) packetFive62x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0+μ.rowLen 1 ≥ 28
  · exact five_transfer (i:=52) fiveAtom3_2_2_1_1x2_2_2_2_1 (by decide) packetFive62x3 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 14
  · by_cases cut1 : μ.rowLen 2 < 13
    · exact five_from_rows (i:=52) fivePath62x0 height (by omega)
    by_cases cut2 : μ.rowLen 3 < 13
    · exact five_from_rows (i:=52) fivePath62x1 height (by omega)
    exact five_from_rows (i:=52) fivePath62x2 height (by omega)
  exact five_from_rows (i:=52) fivePath62x3 height (by omega)

private theorem packetFive63x0 :
    FiveData 53 [4,2,1] [10,8,7,6,6,5,4,3,2,2,1,1,1] 12 10 8 7 12 22 30 37 := by decide +kernel
private theorem packetFive63x1 :
    FiveData 53 [5,2,1,1] [9,8,7,6,5,5,4,3,2,2,1,1,1] 10 9 8 7 10 19 27 34 := by decide +kernel
private theorem packetFive63x2 :
    FiveData 53 [4,2,1,1] [9,8,7,6,6,5,4,3,2,2,1,1,1] 12 9 8 7 12 21 29 36 := by decide +kernel

theorem fiveAt63 {μ : YoungDiagram} (t : Tableau 63 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 53) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 63 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=53) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive63x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=53) fiveAtom5_2_1_1x2_2_2_2_1 (by decide) packetFive63x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 14
  · exact five_transfer (i:=53) fiveAtom4_2_1_1x2_2_2_1_1 (by decide) packetFive63x2 t height
      (by omega) (by omega)
  exact five_from_rows (i:=53) fivePath63x0 height (by omega)

private theorem packetFive64x0 :
    FiveData 54 [3,2,1,1] [13,10,8,7,6,6,4,2,1] 13 12 10 8 13 25 35 43 := by decide +kernel
private theorem packetFive64x1 :
    FiveData 54 [3,2,2,1] [13,10,8,7,6,6,4,1,1] 13 12 10 8 13 25 35 43 := by decide +kernel
private theorem packetFive64x2 :
    FiveData 54 [3,2,2,1,1] [13,10,8,7,6,6,4,1] 13 12 10 8 13 25 35 43 := by decide +kernel
private theorem packetFive64x3 :
    FiveData 54 [7,2,1,1] [9,8,7,6,5,5,3,3,2,2,1,1,1] 10 9 8 7 10 19 27 34 := by decide +kernel
private theorem packetFive64x4 :
    FiveData 54 [6,2,1,1] [9,8,7,6,5,5,4,3,2,2,1,1,1] 10 9 8 7 10 19 27 34 := by decide +kernel

theorem fiveAt64 {μ : YoungDiagram} (t : Tableau 64 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 54) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 64 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0 ≥ 15
  · exact five_transfer (i:=54) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive64x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 0 ≥ 15
  · exact five_transfer (i:=54) fiveAtom3_2_2_1x2_2_2_1_1 (by decide) packetFive64x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 15
  · exact five_transfer (i:=54) fiveAtom3_2_2_1_1x2_2_2_2_1 (by decide) packetFive64x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=54) fiveAtom7_2_1_1x3_3_2_2_1 (by decide) packetFive64x3 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=54) fiveAtom6_2_1_1x3_2_2_2_1 (by decide) packetFive64x4 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 14
  · exact five_from_rows (i:=54) fivePath64x0 height (by omega)
  by_cases cut1 : μ.rowLen 1 < 14
  · exact five_from_rows (i:=54) fivePath64x1 height (by omega)
  by_cases cut2 : μ.rowLen 2 < 14
  · exact five_from_rows (i:=54) fivePath64x2 height (by omega)
  by_cases cut3 : μ.rowLen 3 < 13
  · by_cases cut4 : μ.rowLen 3 < 12
    · exact five_from_rows (i:=54) fivePath64x3 height (by omega)
    exact five_from_rows (i:=54) fivePath64x4 height (by omega)
  by_cases cut4 : μ.rowLen 3 < 14
  · exact five_from_rows (i:=54) fivePath64x5 height (by omega)
  exact five_from_rows (i:=54) fivePath64x6 height (by omega)


#print axioms fiveAt64
end
end KiwiLean.S0047.FiniteCore
