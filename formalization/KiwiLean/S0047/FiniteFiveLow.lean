import KiwiLean.S0047.FiniteFiveLowFirst
import KiwiLean.S0047.FiniteFiveLowSecond
import KiwiLean.S0047.FiniteFiveLowThird
import KiwiLean.S0047.FiniteFiveLowLast
import KiwiLean.S0047.FiniteStripReconstructionTable
import KiwiLean.S0047.FiniteResidualFive

/-! The five-row boundary in active degrees from 23 to 43. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem five_low (s : Fin 49) (active : Active (stripIndex s))
    (large : 23 ≤ (stripIndex s).val+10 ∧ (stripIndex s).val+10 ≤ 43)
    {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ)
    (height : μ.colLen 0 = 5) (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s) :
    Both (finiteSource (stripIndex s)) μ := by
  unfold Active at active
  unfold stripIndex at active large
  simp only at active large
  have cases : s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show stripGap 7 = 6 by decide +kernel] at thin
    exact fiveAt23 t height thin
  · rw [show stripGap 8 = 2 by decide +kernel] at thin
    exact fiveAt24 t height thin
  · rw [show stripGap 9 = 2 by decide +kernel] at thin
    exact fiveAt25 t height thin
  · rw [show stripGap 10 = 4 by decide +kernel] at thin
    exact fiveAt26 t height thin
  · rw [show stripGap 11 = 4 by decide +kernel] at thin
    exact fiveAt27 t height thin
  · rw [show stripGap 12 = 6 by decide +kernel] at thin
    exact fiveAt28 t height thin
  · rw [show stripGap 13 = 6 by decide +kernel] at thin
    exact fiveAt29 t height thin
  · rw [show stripGap 14 = 2 by decide +kernel] at thin
    exact fiveAt30 t height thin
  · rw [show stripGap 15 = 2 by decide +kernel] at thin
    exact fiveAt31 t height thin
  · rw [show stripGap 16 = 2 by decide +kernel] at thin
    exact fiveAt32 t height thin
  · rw [show stripGap 17 = 4 by decide +kernel] at thin
    exact fiveAt33 t height thin
  · rw [show stripGap 18 = 4 by decide +kernel] at thin
    exact fiveAt34 t height thin
  · rw [show stripGap 19 = 2 by decide +kernel] at thin
    exact fiveAt35 t height thin
  · rw [show stripGap 21 = 6 by decide +kernel] at thin
    exact fiveAt37 t height thin
  · rw [show stripGap 22 = 8 by decide +kernel] at thin
    exact fiveAt38 t height thin
  · rw [show stripGap 23 = 9 by decide +kernel] at thin
    exact fiveAt39 t height thin
  · rw [show stripGap 24 = 2 by decide +kernel] at thin
    exact fiveAt40 t height thin
  · rw [show stripGap 25 = 2 by decide +kernel] at thin
    exact fiveAt41 t height thin
  · rw [show stripGap 26 = 4 by decide +kernel] at thin
    exact fiveAt42 t height thin
  · rw [show stripGap 27 = 4 by decide +kernel] at thin
    exact fiveAt43 t height thin

#print axioms five_low
end
end KiwiLean.S0047.FiniteCore
