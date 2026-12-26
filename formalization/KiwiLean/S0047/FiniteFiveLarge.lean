import KiwiLean.S0047.FiniteFiveFirst
import KiwiLean.S0047.FiniteFiveMiddle
import KiwiLean.S0047.FiniteFiveThird
import KiwiLean.S0047.FiniteFiveLast
import KiwiLean.S0047.FiniteStripReconstructionTable
import KiwiLean.S0047.FiniteResidualFive

/-! The five-row boundary in active degrees at least 44. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem five_large (s : Fin 49) (active : Active (stripIndex s))
    (large : 44 ≤ (stripIndex s).val+10)
    {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ)
    (height : μ.colLen 0 = 5) (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s) :
    Both (finiteSource (stripIndex s)) μ := by
  unfold Active at active
  unfold stripIndex at active large
  simp only at active large
  have cases : s = 28 ∨ s = 30 ∨ s = 31 ∨ s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 40 ∨ s = 41 ∨ s = 42 ∨ s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show stripGap 28 = 2 by decide +kernel] at thin
    exact fiveAt44 t height thin
  · rw [show stripGap 30 = 6 by decide +kernel] at thin
    exact fiveAt46 t height thin
  · rw [show stripGap 31 = 8 by decide +kernel] at thin
    exact fiveAt47 t height thin
  · rw [show stripGap 32 = 6 by decide +kernel] at thin
    exact fiveAt48 t height thin
  · rw [show stripGap 33 = 2 by decide +kernel] at thin
    exact fiveAt49 t height thin
  · rw [show stripGap 34 = 8 by decide +kernel] at thin
    exact fiveAt50 t height thin
  · rw [show stripGap 35 = 4 by decide +kernel] at thin
    exact fiveAt51 t height thin
  · rw [show stripGap 36 = 2 by decide +kernel] at thin
    exact fiveAt52 t height thin
  · rw [show stripGap 37 = 2 by decide +kernel] at thin
    exact fiveAt53 t height thin
  · rw [show stripGap 38 = 8 by decide +kernel] at thin
    exact fiveAt54 t height thin
  · rw [show stripGap 40 = 6 by decide +kernel] at thin
    exact fiveAt56 t height thin
  · rw [show stripGap 41 = 6 by decide +kernel] at thin
    exact fiveAt57 t height thin
  · rw [show stripGap 42 = 2 by decide +kernel] at thin
    exact fiveAt58 t height thin
  · rw [show stripGap 43 = 8 by decide +kernel] at thin
    exact fiveAt59 t height thin
  · rw [show stripGap 44 = 11 by decide +kernel] at thin
    exact fiveAt60 t height thin
  · rw [show stripGap 45 = 10 by decide +kernel] at thin
    exact fiveAt61 t height thin
  · rw [show stripGap 46 = 11 by decide +kernel] at thin
    exact fiveAt62 t height thin
  · rw [show stripGap 47 = 2 by decide +kernel] at thin
    exact fiveAt63 t height thin
  · rw [show stripGap 48 = 2 by decide +kernel] at thin
    exact fiveAt64 t height thin

#print axioms five_large
end
end KiwiLean.S0047.FiniteCore
