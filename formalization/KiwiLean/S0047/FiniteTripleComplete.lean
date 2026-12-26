import KiwiLean.S0047.FiniteTripleTwentyFour

/-! No three-row residual is needed from degree 23 onward. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem turn23a : TripleTurn 13 [4,2] [5,3,3,2,2,1,1] := by decide +kernel
private theorem turn23b : TripleTurn 13 [5,4,2,1] [3,2,2,1,1,1,1] := by decide +kernel
private theorem turn23c : TripleTurn 13 [5,3,1] [4,3,2,2,1,1,1] := by decide +kernel
private theorem turn24 : TripleTurn 14 [5,4,1] [4,3,2,2,1,1,1] := by decide +kernel
private theorem turn26 : TripleTurn 16 [6,4,2] [4,3,2,2,1,1,1] := by decide +kernel
private theorem fit26 : ThreeFits 16 [4,2] := by decide +kernel

attribute [local irreducible] finiteSource signedMultiplicity in
theorem triple_complete (s : Fin 49) (active : 13 ≤ (stripIndex s).val)
    {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ)
    (height : μ.colLen 0 = 3) (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s) :
    Both (finiteSource (stripIndex s)) μ := by
  by_cases big : (stripIndex s).val = 15 ∨ 17 ≤ (stripIndex s).val
  · exact triple_from_twenty_seven s big t height thin
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (2,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have card : μ.card = (stripIndex s).val+10 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  have cases : s = 7 ∨ s = 8 ∨ s = 10 := by
    unfold stripIndex at big active
    simp only at big active
    omega
  rcases cases with rfl|rfl|rfl
  · change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 = 23 at E
    rw [show stripGap 7 = 6 by decide +kernel] at thin
    by_cases deep : 4 ≤ μ.rowLen 2
    · exact turned_triple (i:=13) low_rect le_rfl le_rfl turn23b t height (by omega) (by omega) deep
    by_cases gap : μ.rowLen 2+3 ≤ μ.rowLen 1
    · exact turned_triple (i:=13) low_edge le_rfl (by decide) turn23c t height (by omega) (by omega) P
    exact turned_triple (i:=13) low_step (by decide) (by decide) turn23a t height (by omega) (by omega) P
  · change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 = 24 at E
    rw [show stripGap 8 = 2 by decide +kernel] at thin
    by_cases short : μ.rowLen 2 = 1
    · exact turned_triple (i:=14) low_top (by decide) (by decide) turn24 t height (by omega) (by omega) P
    by_cases gap : μ.rowLen 2+2 ≤ μ.rowLen 1
    · exact turned_triple (i:=14) low_gap le_rfl (by decide) turn24 t height (by omega) (by omega) (by omega)
    by_cases wide : μ.rowLen 1 < μ.rowLen 0
    · exact turned_triple (i:=14) low_close (by decide) le_rfl turn24 t height (by omega) (by omega) (by omega)
    have R : μ = three 8 8 8 := by
      apply eq_of_rows
      intro i
      rw [three_row le_rfl le_rfl]
      by_cases small : i < 3
      · interval_cases i <;> simp <;> omega
      rw [rowLen_zero_of_height_le μ (by omega : μ.colLen 0 ≤ i)]
      split_ifs <;> omega
    rw [R]
    exact rectangle_twenty_four
  · change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2 = 26 at E
    rw [show stripGap 10 = 4 by decide +kernel] at thin
    by_cases deep : 4 ≤ μ.rowLen 2
    · exact turned_triple (i:=16) early_thirty le_rfl le_rfl turn26 t height (by omega) (by omega) deep
    by_cases gap : 2 ≤ μ.rowLen 2
    · exact turned_triple (i:=16) low_wide le_rfl (by decide) turn26 t height (by omega) (by omega) gap
    exact triple_transfer (i:=16) low_step (by decide) (by decide) fit26 t height (by omega) (by omega) P

#print axioms triple_complete
end
end KiwiLean.S0047.FiniteCore
