import KiwiLean.S0047.FiniteTurnedFour
import KiwiLean.S0047.FiniteTurnSeeds

/-! Complete four-row coverage for all prescribed finite sources from
46 onward, and for the three even degrees 40, 42 and 44. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

def FourCompleteIndex (i : Fin 55) := 36 ≤ i.val ∨ 30 ≤ i.val ∧ i.val%2 = 0

instance (i : Fin 55) : Decidable (FourCompleteIndex i) := by
  unfold FourCompleteIndex
  infer_instance

private theorem close_indices : ∀ i : Fin 55, FourCompleteIndex i →
    i.val+10 ≤ 4*(peak i+1) →
    i=30 ∨ i=32 ∨ i=34 ∨ i=36 ∨ i=38 ∨ i=42 := by decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 15000
private theorem packet40 : TurnFits 30 [6, 4, 1, 1] [6, 5, 4, 3, 3, 2, 2, 1, 1, 1] 6 := by decide +kernel
private theorem packet42 : TurnFits 32 [6, 4, 2] [7, 5, 4, 3, 3, 2, 2, 2, 1, 1] 7 := by decide +kernel
private theorem packet44 : TurnFits 34 [4, 2, 1, 1] [7, 6, 5, 4, 4, 3, 2, 2, 1, 1, 1] 8 := by decide +kernel
private theorem packet46 : TurnFits 36 [5, 3, 1, 1] [7, 6, 5, 4, 3, 3, 3, 2, 1, 1, 1] 9 := by decide +kernel
private theorem packet48 : TurnFits 38 [7, 3, 2] [8, 6, 5, 4, 3, 2, 2, 2, 2, 1, 1] 8 := by decide +kernel
private theorem packet52 : TurnFits 42 [4, 2, 1, 1] [8, 7, 6, 5, 4, 4, 3, 2, 2, 1, 1, 1] 8 := by decide +kernel

attribute [local irreducible] finiteSource signedMultiplicity in
theorem four_complete (i : Fin 55) (active : FourCompleteIndex i)
    {μ : YoungDiagram} (t : Tableau (i.val+10) μ) (height : μ.colLen 0 = 4) :
    Both (finiteSource i) μ := by
  have I : FourIndex i := by unfold FourIndex;unfold FourCompleteIndex at active;omega
  by_cases room : peak i+2 ≤ μ.rowLen 0
  · exact four_actual i I t height (Or.inr room)
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have card : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,card] at E
  rcases close_indices i active (by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · change ¬ 10+2 ≤ μ.rowLen 0 at room
    change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 = 40 at E
    exact turned_four turn_forty le_rfl le_rfl le_rfl t height
      (by omega) (by omega) (by omega) (by omega) packet40 (by omega)
  · change ¬ 10+2 ≤ μ.rowLen 0 at room
    change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 = 42 at E
    exact turned_four turn_forty_two le_rfl le_rfl le_rfl t height
      (by omega) (by omega) (by omega) (by omega) packet42 (by omega)
  · change ¬ 11+2 ≤ μ.rowLen 0 at room
    change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 = 44 at E
    exact turned_four four_rectangle le_rfl le_rfl le_rfl t height
      (by omega) (by omega) (by omega) (by omega) packet44 (by omega)
  · change ¬ 11+2 ≤ μ.rowLen 0 at room
    change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 = 46 at E
    by_cases q : μ.rowLen 2 = 12
    · exact turned_four turn_low le_rfl le_rfl (by decide) t height
        (by omega) (by omega) (by omega) (by omega) packet46 (by omega)
    exact turned_four turn_high le_rfl (by decide) le_rfl t height
      (by omega) (by omega) (by omega) (by omega) packet46 (by omega)
  · change ¬ 11+2 ≤ μ.rowLen 0 at room
    change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 = 48 at E
    exact turned_four turn_forty_eight le_rfl le_rfl le_rfl t height
      (by omega) (by omega) (by omega) (by omega) packet48 (by omega)
  · change ¬ 12+2 ≤ μ.rowLen 0 at room
    change 0+μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3 = 52 at E
    exact turned_four four_rectangle le_rfl le_rfl le_rfl t height
      (by omega) (by omega) (by omega) (by omega) packet52 (by omega)

#print axioms four_complete
end
end KiwiLean.S0047.FiniteCore
