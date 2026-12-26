import KiwiLean.S0047.FiniteStripReconstructionTable
import KiwiLean.S0047.FiniteFourPaths
import KiwiLean.S0047.FiniteFourLargeAtoms

/-! Source packet witnesses and consecutive target gaps for the intermediate four-row boundary. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000
private theorem packet25x0 : TurnFits 15 [5,3,1,1] [4,3,2,2,1,1,1,1] 4 := by decide +kernel

private theorem fourAt25 {μ : YoungDiagram} (t : Tableau 25 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 15) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 25 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact turned_four (i:=15) turn_low (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet25x0 (by omega)
  by_cases test1 : μ.rowLen 2+3 ≤ μ.rowLen 1
  · exact turned_four (i:=15) atom5311_4411 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet25x0 (by omega)
  by_cases test2 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact turned_four (i:=15) turn_high (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet25x0 (by omega)
  exact four_from_rows (i:=15) path25 height (by omega)

private theorem packet27x0 : TurnFits 17 [6,3,1] [5,4,2,2,1,1,1,1] 5 := by decide +kernel
private theorem packet27x1 : TurnFits 17 [6,3,2,1] [4,3,2,2,1,1,1,1] 4 := by decide +kernel

private theorem fourAt27 {μ : YoungDiagram} (t : Tableau 27 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 17) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 27 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact turned_four (i:=17) atom631_3331 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet27x0 (by omega)
  by_cases test1 : μ.rowLen 2+3 ≤ μ.rowLen 1
  · exact turned_four (i:=17) atom631_4411 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet27x0 (by omega)
  exact turned_four (i:=17) atom6321_3333 (by decide) (by decide) (by decide) t height
    (by omega) (by omega) (by omega) (by omega) packet27x1 (by omega)

private theorem packet29x0 : TurnFits 19 [6,3,1] [5,4,3,2,2,1,1,1] 5 := by decide +kernel

private theorem fourAt29 {μ : YoungDiagram} (t : Tableau 29 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 19) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 29 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact turned_four (i:=19) atom631_3331 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet29x0 (by omega)
  by_cases test1 : μ.rowLen 2+3 ≤ μ.rowLen 1
  · exact turned_four (i:=19) atom631_4411 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet29x0 (by omega)
  by_cases test2 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact turned_four (i:=19) atom631_3322 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet29x0 (by omega)
  by_cases test3 : μ.rowLen 0 ≥ 9
  · exact turned_four (i:=19) atom631_4222 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet29x0 (by omega)
  exact four_from_rows (i:=19) path29 height (by omega)

private theorem packet30x0 : TurnFits 20 [6,5,1] [5,4,3,2,1,1,1,1] 5 := by decide +kernel
private theorem packet30x1 : TurnFits 20 [6,4,1] [5,4,3,2,2,1,1,1] 5 := by decide +kernel
private theorem packet30x2 : TurnFits 20 [6,5,3] [5,3,2,2,1,1,1,1] 5 := by decide +kernel

private theorem fourAt30 {μ : YoungDiagram} (t : Tableau 30 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 20) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 30 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+4 ≤ μ.rowLen 1
  · exact turned_four (i:=20) atom651_5511 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet30x0 (by omega)
  by_cases test1 : μ.rowLen 3+1 ≤ μ.rowLen 2 ∧ μ.rowLen 3 ≥ 2
  · exact turned_four (i:=20) turn38_low (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet30x1 (by omega)
  by_cases test2 : μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact turned_four (i:=20) atom651_4431 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet30x0 (by omega)
  by_cases test3 : μ.rowLen 0 ≥ 9
  · exact turned_four (i:=20) turn38_high (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet30x2 (by omega)
  exact four_from_rows (i:=20) path30 height (by omega)

private theorem packet31x0 : TurnFits 21 [6,3,1] [6,4,3,2,2,1,1,1,1] 6 := by decide +kernel
private theorem packet31x1 : TurnFits 21 [6,3,1,1] [5,4,3,2,2,1,1,1,1] 5 := by decide +kernel

private theorem fourAt31 {μ : YoungDiagram} (t : Tableau 31 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 21) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 31 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact turned_four (i:=21) atom631_3331 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet31x0 (by omega)
  by_cases test1 : μ.rowLen 0 ≥ 10
  · exact turned_four (i:=21) atom631_4411 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet31x0 (by omega)
  by_cases test2 : μ.rowLen 0 ≥ 9
  · exact turned_four (i:=21) atom631_3322 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet31x0 (by omega)
  exact turned_four (i:=21) atom6311_3332 (by decide) (by decide) (by decide) t height
    (by omega) (by omega) (by omega) (by omega) packet31x1 (by omega)

private theorem packet32x0 : TurnFits 22 [6,4,1,1] [5,4,3,2,2,1,1,1,1] 5 := by decide +kernel
private theorem packet32x1 : PeakFits 22 [3,2,1] 9 := by decide +kernel
private theorem packet32x2 : TurnFits 22 [6,4,1] [6,4,3,2,2,1,1,1,1] 6 := by decide +kernel

private theorem fourAt32 {μ : YoungDiagram} (t : Tableau 32 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 22) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 32 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3 ≥ 3
  · exact turned_four (i:=22) turn_forty (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet32x0 (by omega)
  by_cases test1 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact four_transfer (i:=22) four_lower (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨_,packet32x1,by omega⟩)
  by_cases test2 : μ.rowLen 3 ≥ 2
  · exact turned_four (i:=22) turn38_low (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet32x2 (by omega)
  exact turned_four (i:=22) atom641_4331 (by decide) (by decide) (by decide) t height
    (by omega) (by omega) (by omega) (by omega) packet32x2 (by omega)

private theorem packet33x0 : TurnFits 23 [3,2,1] [6,5,4,3,3,2,2,1,1] 6 := by decide +kernel
private theorem packet33x1 : TurnFits 23 [7,3,2] [6,4,3,2,2,1,1,1,1] 6 := by decide +kernel
private theorem packet33x2 : TurnFits 23 [7,3,1] [6,5,3,2,2,1,1,1,1] 6 := by decide +kernel

private theorem fourAt33 {μ : YoungDiagram} (t : Tableau 33 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 23) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 33 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact turned_four (i:=23) four_lower (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet33x0 (by omega)
  by_cases test1 : μ.rowLen 3 ≥ 3
  · exact turned_four (i:=23) turn_forty_eight (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet33x1 (by omega)
  exact turned_four (i:=23) atom731_4331 (by decide) (by decide) (by decide) t height
    (by omega) (by omega) (by omega) (by omega) packet33x2 (by omega)

private theorem packet34x0 : TurnFits 24 [4,2,1] [6,5,4,3,3,2,2,1,1] 6 := by decide +kernel
private theorem packet34x1 : TurnFits 24 [5,2,1] [6,5,4,3,2,2,2,1,1] 6 := by decide +kernel
private theorem packet34x2 : TurnFits 24 [5,3,2] [6,4,3,3,2,2,2,1,1] 6 := by decide +kernel
private theorem packet34x3 : TurnFits 24 [7,5,1] [6,5,3,2,1,1,1,1,1] 6 := by decide +kernel

private theorem fourAt34 {μ : YoungDiagram} (t : Tableau 34 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 24) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 34 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact turned_four (i:=24) atom421_2221 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet34x0 (by omega)
  by_cases test1 : μ.rowLen 2+2 ≤ μ.rowLen 1
  · exact turned_four (i:=24) atom521_3311 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet34x1 (by omega)
  by_cases test2 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact turned_four (i:=24) atom532_3322 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet34x2 (by omega)
  exact turned_four (i:=24) atom751_4333 (by decide) (by decide) (by decide) t height
    (by omega) (by omega) (by omega) (by omega) packet34x3 (by omega)

private theorem packet35x0 : TurnFits 25 [3,2,1] [7,5,4,3,3,2,2,1,1,1] 7 := by decide +kernel
private theorem packet35x1 : TurnFits 25 [3,2,1,1] [6,5,4,3,3,2,2,1,1,1] 6 := by decide +kernel

private theorem fourAt35 {μ : YoungDiagram} (t : Tableau 35 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 25) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 35 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact turned_four (i:=25) four_lower (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet35x0 (by omega)
  exact turned_four (i:=25) atom3211_2221 (by decide) (by decide) (by decide) t height
    (by omega) (by omega) (by omega) (by omega) packet35x1 (by omega)

private theorem packet37x0 : PeakFits 27 [3,2,1] 10 := by decide +kernel
private theorem packet37x1 : TurnFits 27 [7,3,3,1] [6,4,3,2,2,2,1,1,1,1] 6 := by decide +kernel
private theorem packet37x2 : PeakFits 27 [3,2,1,1] 10 := by decide +kernel
private theorem packet37x3 : TurnFits 27 [7,3,1,1] [6,5,4,2,2,2,1,1,1,1] 6 := by decide +kernel

private theorem fourAt37 {μ : YoungDiagram} (t : Tableau 37 μ) (height : μ.colLen 0 = 4)
    (_thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+6) :
    Both (finiteSource 27) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 37 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 0 ≥ 12 ∧ μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact four_transfer (i:=27) four_lower (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨_,packet37x0,by omega⟩)
  by_cases test1 : μ.rowLen 0 ≥ 13
  · exact four_transfer (i:=27) four_upper (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨_,packet37x0,by omega⟩)
  by_cases test2 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact turned_four (i:=27) atom7331_4433 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet37x1 (by omega)
  by_cases test3 : μ.rowLen 0 ≥ 12
  · exact four_transfer (i:=27) atom3211_2221 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨_,packet37x2,by omega⟩)
  by_cases test4 : μ.rowLen 3+2 ≤ μ.rowLen 2
  · exact turned_four (i:=27) atom7331_4442 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet37x1 (by omega)
  by_cases test5 : μ.rowLen 3+1 ≤ μ.rowLen 2
  · exact turned_four (i:=27) atom7311_4332 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet37x3 (by omega)
  exact four_from_rows (i:=27) path37 height (by omega)

private theorem packet39x0 : TurnFits 29 [6,5,1] [6,5,4,3,3,2,2,1,1] 6 := by decide +kernel
private theorem packet39x1 : TurnFits 29 [7,5,1] [6,5,4,3,3,2,1,1,1] 6 := by decide +kernel

private theorem fourAt39 {μ : YoungDiagram} (t : Tableau 39 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+9) :
    Both (finiteSource 29) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 39 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+4 ≤ μ.rowLen 1
  · exact turned_four (i:=29) atom651_5511 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet39x0 (by omega)
  by_cases test1 : μ.rowLen 3+3 ≤ μ.rowLen 2
  · exact turned_four (i:=29) atom751_4441 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet39x1 (by omega)
  by_cases test2 : μ.rowLen 1+1 ≤ μ.rowLen 0
  · exact turned_four (i:=29) atom751_4333 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet39x1 (by omega)
  by_cases test3 : μ.rowLen 2+1 ≤ μ.rowLen 1
  · exact turned_four (i:=29) atom751_4432 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet39x1 (by omega)
  exact four_from_rows (i:=29) path39 height (by omega)

private theorem packet41x0 : TurnFits 31 [6,5,1] [7,5,4,3,3,2,2,1,1,1] 7 := by decide +kernel
private theorem packet41x1 : TurnFits 31 [7,5,1] [7,5,4,3,3,2,1,1,1,1] 7 := by decide +kernel

private theorem fourAt41 {μ : YoungDiagram} (t : Tableau 41 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+2) :
    Both (finiteSource 31) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 41 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+4 ≤ μ.rowLen 1
  · exact turned_four (i:=31) atom651_5511 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet41x0 (by omega)
  by_cases test1 : μ.rowLen 3+3 ≤ μ.rowLen 2
  · exact turned_four (i:=31) atom751_4441 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet41x1 (by omega)
  by_cases test2 : μ.rowLen 1+1 ≤ μ.rowLen 0
  · exact turned_four (i:=31) atom751_4333 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet41x1 (by omega)
  exact turned_four (i:=31) atom751_4432 (by decide) (by decide) (by decide) t height
    (by omega) (by omega) (by omega) (by omega) packet41x1 (by omega)

private theorem packet43x0 : TurnFits 33 [5,2,1] [7,6,5,4,4,3,2,2,1,1] 8 := by decide +kernel
private theorem packet43x1 : TurnFits 33 [6,5,2] [7,5,4,3,3,2,2,2,1,1] 7 := by decide +kernel

private theorem fourAt43 {μ : YoungDiagram} (t : Tableau 43 μ) (height : μ.colLen 0 = 4)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) :
    Both (finiteSource 33) μ := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (3,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = 43 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  by_cases test0 : μ.rowLen 2+2 ≤ μ.rowLen 1
  · exact turned_four (i:=33) atom521_3311 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet43x0 (by omega)
  by_cases test1 : μ.rowLen 3+3 ≤ μ.rowLen 2
  · exact turned_four (i:=33) atom652_4441 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet43x1 (by omega)
  by_cases test2 : μ.rowLen 1+1 ≤ μ.rowLen 0
  · exact turned_four (i:=33) atom652_4333 (by decide) (by decide) (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet43x1 (by omega)
  exact four_from_rows (i:=33) path43 height (by omega)


def EarlyFour (n : ℕ) := n = 25 ∨ n = 27 ∨ (29 ≤ n ∧ n ≤ 35) ∨ n = 37 ∨ n = 39 ∨ n = 41 ∨ n = 43

theorem four_early (s : Fin 49) (active : EarlyFour ((stripIndex s).val+10))
    {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ)
    (height : μ.colLen 0 = 4) (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s) :
    Both (finiteSource (stripIndex s)) μ := by
  unfold EarlyFour stripIndex at active
  simp only at active
  have cases : s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 21 ∨ s = 23 ∨ s = 25 ∨ s = 27 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show stripGap 9 = 2 by decide +kernel] at thin
    exact fourAt25 t height thin
  · rw [show stripGap 11 = 4 by decide +kernel] at thin
    exact fourAt27 t height thin
  · rw [show stripGap 13 = 6 by decide +kernel] at thin
    exact fourAt29 t height thin
  · rw [show stripGap 14 = 2 by decide +kernel] at thin
    exact fourAt30 t height thin
  · rw [show stripGap 15 = 2 by decide +kernel] at thin
    exact fourAt31 t height thin
  · rw [show stripGap 16 = 2 by decide +kernel] at thin
    exact fourAt32 t height thin
  · rw [show stripGap 17 = 4 by decide +kernel] at thin
    exact fourAt33 t height thin
  · rw [show stripGap 18 = 4 by decide +kernel] at thin
    exact fourAt34 t height thin
  · rw [show stripGap 19 = 2 by decide +kernel] at thin
    exact fourAt35 t height thin
  · rw [show stripGap 21 = 6 by decide +kernel] at thin
    exact fourAt37 t height thin
  · rw [show stripGap 23 = 9 by decide +kernel] at thin
    exact fourAt39 t height thin
  · rw [show stripGap 25 = 2 by decide +kernel] at thin
    exact fourAt41 t height thin
  · rw [show stripGap 27 = 4 by decide +kernel] at thin
    exact fourAt43 t height thin

#print axioms four_early
end
end KiwiLean.S0047.FiniteCore
