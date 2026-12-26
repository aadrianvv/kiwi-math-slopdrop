import KiwiLean.S0047.FiniteFiveLowSecondPaths

/-! Verification of the signed packet inequalities for targets with five rows. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packetFive27x0 :
    FiveData 17 [4,2,1] [5,4,3,2,2,2,1,1] 6 5 4 3 6 11 15 18 := by decide +kernel
private theorem packetFive27x1 :
    FiveData 17 [3,2,1] [5,4,3,3,2,2,1,1] 6 5 4 4 6 11 15 19 := by decide +kernel
private theorem packetFive27x2 :
    FiveData 17 [6,3,2,1] [4,3,2,2,1,1,1,1] 4 4 4 3 4 8 12 15 := by decide +kernel

theorem fiveAt27 {μ : YoungDiagram} (t : Tableau 27 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 17) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 27 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0 ≥ 8 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 20
  · exact five_transfer (i:=17) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive27x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 0 ≥ 8 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 24
  · exact five_transfer (i:=17) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive27x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 26
  · exact five_transfer (i:=17) fiveAtom6_3_2_1x3_3_3_2_1 (by decide) packetFive27x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 4 ≥ 2 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 25
  · exact five_transfer (i:=17) fiveAtom6_3_2_1x3_3_2_2_2 (by decide) packetFive27x2 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 7
  · by_cases cut1 : μ.rowLen 2 < 6
    · exact five_from_rows (i:=17) fivePath27x0 height (by omega)
    by_cases cut2 : μ.rowLen 3 < 6
    · exact five_from_rows (i:=17) fivePath27x1 height (by omega)
    exact five_from_rows (i:=17) fivePath27x2 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 8
  · by_cases cut2 : μ.rowLen 1 < 7
    · by_cases cut3 : μ.rowLen 1 < 6
      · exact five_from_rows (i:=17) fivePath27x3 height (by omega)
      by_cases cut4 : μ.rowLen 2 < 6
      · exact five_from_rows (i:=17) fivePath27x4 height (by omega)
      by_cases cut5 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=17) fivePath27x5 height (by omega)
      by_cases cut6 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=17) fivePath27x6 height (by omega)
      exact five_from_rows (i:=17) fivePath27x7 height (by omega)
    by_cases cut3 : μ.rowLen 2 < 6
    · by_cases cut4 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=17) fivePath27x8 height (by omega)
      exact five_from_rows (i:=17) fivePath27x9 height (by omega)
    by_cases cut4 : μ.rowLen 2 < 7
    · by_cases cut5 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=17) fivePath27x10 height (by omega)
      exact five_from_rows (i:=17) fivePath27x11 height (by omega)
    by_cases cut5 : μ.rowLen 3 < 4
    · exact five_from_rows (i:=17) fivePath27x12 height (by omega)
    exact five_from_rows (i:=17) fivePath27x13 height (by omega)
  by_cases cut2 : μ.rowLen 0 < 9
  · by_cases cut3 : μ.rowLen 1 < 6
    · exact five_from_rows (i:=17) fivePath27x14 height (by omega)
    by_cases cut4 : μ.rowLen 1 < 7
    · exact five_from_rows (i:=17) fivePath27x15 height (by omega)
    exact five_from_rows (i:=17) fivePath27x16 height (by omega)
  exact five_from_rows (i:=17) fivePath27x17 height (by omega)

private theorem packetFive28x0 :
    FiveData 18 [3,2,1] [7,6,5,4] 7 6 5 4 7 13 18 22 := by decide +kernel
private theorem packetFive28x1 :
    FiveData 18 [4,2,1] [7,6,5,3] 7 6 5 3 7 13 18 21 := by decide +kernel
private theorem packetFive28x2 :
    FiveData 18 [6,4,2] [4,3,3,2,2,1,1] 6 4 4 2 6 10 14 16 := by decide +kernel

theorem fiveAt28 {μ : YoungDiagram} (t : Tableau 28 μ) (height : μ.colLen 0 = 5)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 18) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (4,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 28 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 1+1 ≤ μ.rowLen 0 ∧ μ.rowLen 0+μ.rowLen 1 ≥ 16 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 27
  · exact five_transfer (i:=18) fiveAtom3_2_1x2_1_1_1_1 (by decide) packetFive28x0 t height
      (by omega) (by omega)
  by_cases test1 : μ.rowLen 0+μ.rowLen 1 ≥ 17 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 27
  · exact five_transfer (i:=18) fiveAtom4_2_1x2_2_1_1_1 (by decide) packetFive28x1 t height
      (by omega) (by omega)
  by_cases test2 : μ.rowLen 2+1 ≤ μ.rowLen 1 ∧ μ.rowLen 0 ≥ 9 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 22 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 26
  · exact five_transfer (i:=18) fiveAtom6_4_2x3_3_2_2_2 (by decide) packetFive28x2 t height
      (by omega) (by omega)
  by_cases test3 : μ.rowLen 0 ≥ 10 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 ≥ 22 ∧ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 ≥ 26
  · exact five_transfer (i:=18) fiveAtom6_4_2x4_2_2_2_2 (by decide) packetFive28x2 t height
      (by omega) (by omega)
  by_cases cut0 : μ.rowLen 0 < 8
  · by_cases cut1 : μ.rowLen 0 < 7
    · by_cases cut2 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=18) fivePath28x0 height (by omega)
      exact five_from_rows (i:=18) fivePath28x1 height (by omega)
    by_cases cut2 : μ.rowLen 1 < 7
    · by_cases cut3 : μ.rowLen 2 < 6
      · exact five_from_rows (i:=18) fivePath28x2 height (by omega)
      by_cases cut4 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=18) fivePath28x3 height (by omega)
      exact five_from_rows (i:=18) fivePath28x4 height (by omega)
    by_cases cut3 : μ.rowLen 2 < 6
    · exact five_from_rows (i:=18) fivePath28x5 height (by omega)
    by_cases cut4 : μ.rowLen 2 < 7
    · by_cases cut5 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=18) fivePath28x6 height (by omega)
      by_cases cut6 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=18) fivePath28x7 height (by omega)
      exact five_from_rows (i:=18) fivePath28x8 height (by omega)
    by_cases cut5 : μ.rowLen 3 < 5
    · exact five_from_rows (i:=18) fivePath28x9 height (by omega)
    by_cases cut6 : μ.rowLen 3 < 6
    · exact five_from_rows (i:=18) fivePath28x10 height (by omega)
    exact five_from_rows (i:=18) fivePath28x11 height (by omega)
  by_cases cut1 : μ.rowLen 0 < 9
  · by_cases cut2 : μ.rowLen 1 < 7
    · by_cases cut3 : μ.rowLen 1 < 6
      · exact five_from_rows (i:=18) fivePath28x12 height (by omega)
      by_cases cut4 : μ.rowLen 2 < 6
      · exact five_from_rows (i:=18) fivePath28x13 height (by omega)
      by_cases cut5 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=18) fivePath28x14 height (by omega)
      by_cases cut6 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=18) fivePath28x15 height (by omega)
      exact five_from_rows (i:=18) fivePath28x16 height (by omega)
    by_cases cut3 : μ.rowLen 1 < 8
    · by_cases cut4 : μ.rowLen 2 < 6
      · by_cases cut5 : μ.rowLen 3 < 5
        · exact five_from_rows (i:=18) fivePath28x17 height (by omega)
        exact five_from_rows (i:=18) fivePath28x18 height (by omega)
      by_cases cut5 : μ.rowLen 2 < 7
      · by_cases cut6 : μ.rowLen 3 < 5
        · exact five_from_rows (i:=18) fivePath28x19 height (by omega)
        by_cases cut7 : μ.rowLen 3 < 6
        · exact five_from_rows (i:=18) fivePath28x20 height (by omega)
        exact five_from_rows (i:=18) fivePath28x21 height (by omega)
      by_cases cut6 : μ.rowLen 3 < 4
      · exact five_from_rows (i:=18) fivePath28x22 height (by omega)
      by_cases cut7 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=18) fivePath28x23 height (by omega)
      exact five_from_rows (i:=18) fivePath28x24 height (by omega)
    by_cases cut4 : μ.rowLen 2 < 6
    · by_cases cut5 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=18) fivePath28x25 height (by omega)
      by_cases cut6 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=18) fivePath28x26 height (by omega)
      exact five_from_rows (i:=18) fivePath28x27 height (by omega)
    by_cases cut5 : μ.rowLen 2 < 7
    · by_cases cut6 : μ.rowLen 3 < 4
      · exact five_from_rows (i:=18) fivePath28x28 height (by omega)
      by_cases cut7 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=18) fivePath28x29 height (by omega)
      exact five_from_rows (i:=18) fivePath28x30 height (by omega)
    by_cases cut6 : μ.rowLen 2 < 8
    · by_cases cut7 : μ.rowLen 3 < 4
      · exact five_from_rows (i:=18) fivePath28x31 height (by omega)
      exact five_from_rows (i:=18) fivePath28x32 height (by omega)
    by_cases cut7 : μ.rowLen 3 < 3
    · exact five_from_rows (i:=18) fivePath28x33 height (by omega)
    exact five_from_rows (i:=18) fivePath28x34 height (by omega)
  by_cases cut2 : μ.rowLen 0 < 10
  · by_cases cut3 : μ.rowLen 1 < 7
    · by_cases cut4 : μ.rowLen 1 < 6
      · exact five_from_rows (i:=18) fivePath28x35 height (by omega)
      by_cases cut5 : μ.rowLen 2 < 6
      · by_cases cut6 : μ.rowLen 3 < 5
        · exact five_from_rows (i:=18) fivePath28x36 height (by omega)
        exact five_from_rows (i:=18) fivePath28x37 height (by omega)
      by_cases cut6 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=18) fivePath28x38 height (by omega)
      by_cases cut7 : μ.rowLen 3 < 6
      · exact five_from_rows (i:=18) fivePath28x39 height (by omega)
      exact five_from_rows (i:=18) fivePath28x40 height (by omega)
    by_cases cut4 : μ.rowLen 1 < 8
    · by_cases cut5 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=18) fivePath28x41 height (by omega)
      by_cases cut6 : μ.rowLen 2 < 6
      · by_cases cut7 : μ.rowLen 3 < 5
        · exact five_from_rows (i:=18) fivePath28x42 height (by omega)
        exact five_from_rows (i:=18) fivePath28x43 height (by omega)
      by_cases cut7 : μ.rowLen 2 < 7
      · exact five_from_rows (i:=18) fivePath28x44 height (by omega)
      exact five_from_rows (i:=18) fivePath28x45 height (by omega)
    by_cases cut5 : μ.rowLen 1 < 9
    · by_cases cut6 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=18) fivePath28x46 height (by omega)
      exact five_from_rows (i:=18) fivePath28x47 height (by omega)
    exact five_from_rows (i:=18) fivePath28x48 height (by omega)
  by_cases cut3 : μ.rowLen 0 < 11
  · by_cases cut4 : μ.rowLen 1 < 6
    · by_cases cut5 : μ.rowLen 3 < 5
      · exact five_from_rows (i:=18) fivePath28x49 height (by omega)
      exact five_from_rows (i:=18) fivePath28x50 height (by omega)
    by_cases cut5 : μ.rowLen 1 < 7
    · by_cases cut6 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=18) fivePath28x51 height (by omega)
      by_cases cut7 : μ.rowLen 2 < 6
      · by_cases cut8 : μ.rowLen 3 < 5
        · exact five_from_rows (i:=18) fivePath28x52 height (by omega)
        exact five_from_rows (i:=18) fivePath28x53 height (by omega)
      exact five_from_rows (i:=18) fivePath28x54 height (by omega)
    by_cases cut6 : μ.rowLen 1 < 8
    · by_cases cut7 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=18) fivePath28x55 height (by omega)
      exact five_from_rows (i:=18) fivePath28x56 height (by omega)
    by_cases cut7 : μ.rowLen 1 < 9
    · exact five_from_rows (i:=18) fivePath28x57 height (by omega)
    exact five_from_rows (i:=18) fivePath28x58 height (by omega)
  by_cases cut4 : μ.rowLen 0 < 12
  · by_cases cut5 : μ.rowLen 1 < 7
    · by_cases cut6 : μ.rowLen 2 < 5
      · exact five_from_rows (i:=18) fivePath28x59 height (by omega)
      exact five_from_rows (i:=18) fivePath28x60 height (by omega)
    by_cases cut6 : μ.rowLen 1 < 8
    · exact five_from_rows (i:=18) fivePath28x61 height (by omega)
    exact five_from_rows (i:=18) fivePath28x62 height (by omega)
  exact five_from_rows (i:=18) fivePath28x63 height (by omega)


#print axioms fiveAt28
end
end KiwiLean.S0047.FiniteCore
