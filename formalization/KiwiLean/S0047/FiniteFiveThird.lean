import KiwiLean.S0047.FiniteFivePaths

/-! Verification of the signed packet inequalities for targets with five rows. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetFive56x0 :
    FiveData 46 [4,2,1] [9,8,7,5,4,4,3,3,2,2,1,1] 9 8 8 7 9 17 25 32 := by decide +kernel
private theorem packetFive56x1 :
    FiveData 46 [4,3,1] [9,8,6,5,4,4,3,3,2,2,1,1] 9 8 8 6 9 17 25 31 := by decide +kernel
private theorem packetFive56x2 :
    FiveData 46 [4,3,2] [9,7,6,5,4,4,3,3,2,2,1,1] 9 8 7 6 9 17 24 30 := by decide +kernel
private theorem packetFive56x3 :
    FiveData 46 [3,2,1] [9,8,7,6,4,4,3,3,2,2,1,1] 9 8 8 7 9 17 25 32 := by decide +kernel

theorem fiveAt56 {μ : YoungDiagram} (t : Tableau 56 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 46) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 56 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=46) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive56x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact five_transfer (i:=46) fiveAtom4_3_1x2_2_2_1_1 (by decide) packetFive56x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=46) fiveAtom4_3_2x2_2_2_2_1 (by decide) packetFive56x2 t height
      (by omega) (by omega)
  exact five_transfer (i:=46) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive56x3 t height
    (by omega) (by omega)

private theorem packetFive57x0 :
    FiveData 47 [4,2,1] [9,8,7,5,5,4,3,3,2,2,1,1] 10 9 8 7 10 19 27 34 := by decide +kernel
private theorem packetFive57x1 :
    FiveData 47 [4,3,1] [9,8,6,5,5,4,3,3,2,2,1,1] 10 9 8 6 10 19 27 33 := by decide +kernel
private theorem packetFive57x2 :
    FiveData 47 [4,3,2] [9,7,6,5,5,4,3,3,2,2,1,1] 10 9 7 6 10 19 26 32 := by decide +kernel
private theorem packetFive57x3 :
    FiveData 47 [3,2,1] [9,8,7,6,5,4,3,3,2,2,1,1] 9 8 7 6 9 17 24 30 := by decide +kernel

theorem fiveAt57 {μ : YoungDiagram} (t : Tableau 57 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 47) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 57 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=47) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive57x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact five_transfer (i:=47) fiveAtom4_3_1x2_2_2_1_1 (by decide) packetFive57x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 4+1 ≤ μ.rowLen 3
  · exact five_transfer (i:=47) fiveAtom4_3_2x2_2_2_2_1 (by decide) packetFive57x2 t height
      (by omega) (by omega)
  exact five_transfer (i:=47) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive57x3 t height
    (by omega) (by omega)

private theorem packetFive58x0 :
    FiveData 48 [3,2,1,1] [9,8,7,6,4,4,3,3,2,2,1,1,1] 9 8 8 7 9 17 25 32 := by decide +kernel
private theorem packetFive58x1 :
    FiveData 48 [4,2,1,1] [9,8,7,5,4,4,3,3,2,2,1,1,1] 9 8 8 7 9 17 25 32 := by decide +kernel
private theorem packetFive58x2 :
    FiveData 48 [4,3,1,1] [9,8,6,5,4,4,3,3,2,2,1,1,1] 9 8 8 6 9 17 25 31 := by decide +kernel

theorem fiveAt58 {μ : YoungDiagram} (t : Tableau 58 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 48) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 58 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=48) fiveAtom3_2_1_1x2_2_1_1_1 (by decide) packetFive58x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact five_transfer (i:=48) fiveAtom4_2_1_1x2_2_2_1_1 (by decide) packetFive58x1 t height
      (by omega) (by omega)
  exact five_transfer (i:=48) fiveAtom4_3_1_1x2_2_2_2_1 (by decide) packetFive58x2 t height
    (by omega) (by omega)

private theorem packetFive59x0 :
    FiveData 49 [4,2,1] [9,8,7,6,5,4,4,3,2,2,1,1] 9 8 8 7 9 17 25 32 := by decide +kernel
private theorem packetFive59x1 :
    FiveData 49 [4,4,2,1] [8,7,6,5,5,4,4,3,2,2,1,1] 10 8 8 7 10 18 26 33 := by decide +kernel
private theorem packetFive59x2 :
    FiveData 49 [3,2,1] [12,10,8,7,5,4,4,2,1] 12 10 8 8 12 22 30 38 := by decide +kernel
private theorem packetFive59x3 :
    FiveData 49 [3,2,2,1,1] [12,10,8,7,5,4,4] 12 10 8 8 12 22 30 38 := by decide +kernel
private theorem packetFive59x4 :
    FiveData 49 [7,4,1] [9,8,6,5,4,3,3,3,2,2,1,1] 9 9 8 6 9 18 26 32 := by decide +kernel

theorem fiveAt59 {μ : YoungDiagram} (t : Tableau 59 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+8) :
    Both (finiteSource 49) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 59 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact five_transfer (i:=49) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive59x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact five_transfer (i:=49) fiveAtom4_4_2_1x3_3_3_1_1 (by decide) packetFive59x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 0 ≥ 14
  · exact five_transfer (i:=49) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive59x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0 ≥ 14
  · exact five_transfer (i:=49) fiveAtom3_2_2_1_1x2_2_2_2_1 (by decide) packetFive59x3 t height
      (by omega) (by omega)
  by_cases test4 : μ.rowLen 1+1 ≤ μ.rowLen 0
  · exact five_transfer (i:=49) fiveAtom4_4_2_1x3_2_2_2_2 (by decide) packetFive59x1 t height
      (by omega) (by omega)
  by_cases test5 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact five_transfer (i:=49) fiveAtom7_4_1x3_3_3_2_1 (by decide) packetFive59x4 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 13
  · exact five_from_rows (i:=49) fivePath59x0 height (by omega)
  exact five_from_rows (i:=49) fivePath59x1 height (by omega)


#print axioms fiveAt59
end
end KiwiLean.S0047.FiniteCore
