import KiwiLean.S0047.FiniteEarlyTripleSeeds

/-! The three-row strip induction reaches degree 25 and every degree
from 27. Each of the seven extra indices needs just two source packets. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem fit25_0 : TripleTurn 15 [3, 1, 1] [5, 4, 3, 3, 2, 1, 1, 1] := by decide +kernel
private theorem fit25_1 : TripleTurn 15 [4, 2, 1] [5, 3, 3, 2, 2, 1, 1, 1] := by decide +kernel
private theorem fit27_0 : TripleTurn 17 [4, 2, 1] [5, 4, 3, 2, 2, 2, 1, 1] := by decide +kernel
private theorem fit27_1 : TripleTurn 17 [4, 2, 2, 1] [4, 3, 3, 2, 2, 2, 1, 1] := by decide +kernel
private theorem fit28_0 : ThreeFits 18 [4, 2, 1] := by decide +kernel
private theorem fit28_1 : ThreeFits 18 [4, 2, 1] := by decide +kernel
private theorem fit29_0 : ThreeFits 19 [3, 1, 1] := by decide +kernel
private theorem fit29_1 : TripleTurn 19 [5, 3, 2] [5, 3, 3, 2, 2, 2, 1, 1] := by decide +kernel
private theorem fit30_0 : ThreeFits 20 [3, 1, 1] := by decide +kernel
private theorem fit30_1 : TripleTurn 20 [6, 4, 2] [5, 3, 3, 2, 2, 1, 1, 1] := by decide +kernel
private theorem fit31_0 : ThreeFits 21 [3, 1, 1] := by decide +kernel
private theorem fit31_1 : TripleTurn 21 [3, 2, 1, 1] [5, 4, 4, 3, 3, 2, 1, 1, 1] := by decide +kernel
private theorem fit33_0 : ThreeFits 23 [3, 1, 1] := by decide +kernel
private theorem fit33_1 : TripleTurn 23 [7, 3, 2] [6, 4, 3, 2, 2, 1, 1, 1, 1] := by decide +kernel

attribute [local irreducible] finiteSource signedMultiplicity in
theorem triple_from_twenty_seven (s : Fin 49)
    (active : (stripIndex s).val = 15 ∨ 17 ≤ (stripIndex s).val)
    {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ)
    (height : μ.colLen 0 = 3) (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s) :
    Both (finiteSource (stripIndex s)) μ := by
  by_cases big : TripleIndex (stripIndex s)
  · exact triple_actual s big t height thin
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (2,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = (stripIndex s).val+10 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  have cases : s = 9 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 17 := by
    unfold TripleIndex stripIndex at big
    unfold stripIndex at active
    simp only at big active
    omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 = 25 at E
    rw [show stripGap 9 = 2 by decide +kernel] at thin
    by_cases gap : μ.rowLen 2+1 ≤ μ.rowLen 1
    · exact turned_triple (i:=15) triple_lower (by decide) (by decide) fit25_0 t height
        (by omega) (by omega) (by omega)
    exact turned_triple (i:=15) early_upper (by decide) (by decide) fit25_1 t height
      (by omega) (by omega) (by omega)
  · change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 = 27 at E
    rw [show stripGap 11 = 4 by decide +kernel] at thin
    by_cases gap : μ.rowLen 2+2 ≤ μ.rowLen 1
    · exact turned_triple (i:=17) early_lower (by decide) (by decide) fit27_0 t height
        (by omega) (by omega) (by omega)
    exact turned_triple (i:=17) early_square (by decide) (by decide) fit27_1 t height
      (by omega) (by omega) (by omega)
  · change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 = 28 at E
    rw [show stripGap 12 = 6 by decide +kernel] at thin
    by_cases gap : μ.rowLen 2+2 ≤ μ.rowLen 1
    · exact triple_transfer (i:=18) early_lower (by decide) (by decide) fit28_0 t height
        (by omega) (by omega) (by omega)
    exact triple_transfer (i:=18) early_upper (by decide) (by decide) fit28_1 t height
      (by omega) (by omega) (by omega)
  · change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 = 29 at E
    rw [show stripGap 13 = 6 by decide +kernel] at thin
    by_cases gap : μ.rowLen 2+1 ≤ μ.rowLen 1
    · exact triple_transfer (i:=19) triple_lower (by decide) (by decide) fit29_0 t height
        (by omega) (by omega) (by omega)
    exact turned_triple (i:=19) early_offset (by decide) (by decide) fit29_1 t height
      (by omega) (by omega) (by omega)
  · change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 = 30 at E
    rw [show stripGap 14 = 2 by decide +kernel] at thin
    by_cases gap : μ.rowLen 2+1 ≤ μ.rowLen 1
    · exact triple_transfer (i:=20) triple_lower (by decide) (by decide) fit30_0 t height
        (by omega) (by omega) (by omega)
    exact turned_triple (i:=20) early_thirty (by decide) (by decide) fit30_1 t height
      (by omega) (by omega) (by omega)
  · change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 = 31 at E
    rw [show stripGap 15 = 2 by decide +kernel] at thin
    by_cases gap : μ.rowLen 2+1 ≤ μ.rowLen 1
    · exact triple_transfer (i:=21) triple_lower (by decide) (by decide) fit31_0 t height
        (by omega) (by omega) (by omega)
    exact turned_triple (i:=21) triple_near (by decide) (by decide) fit31_1 t height
      (by omega) (by omega) (by omega)
  · change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 = 33 at E
    rw [show stripGap 17 = 4 by decide +kernel] at thin
    by_cases gap : μ.rowLen 2+1 ≤ μ.rowLen 1
    · exact triple_transfer (i:=23) triple_lower (by decide) (by decide) fit33_0 t height
        (by omega) (by omega) (by omega)
    exact turned_triple (i:=23) early_thirty_three (by decide) (by decide) fit33_1 t height
      (by omega) (by omega) (by omega)

#print axioms triple_from_twenty_seven
end
end KiwiLean.S0047.FiniteCore
