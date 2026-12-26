import KiwiLean.S0047.FiniteOff25
import KiwiLean.S0047.FiniteSixClosed26
import KiwiLean.S0047.FiniteSixClosed30
import KiwiLean.S0047.FiniteSixClosed37
import KiwiLean.S0047.FiniteSixClosed40
import KiwiLean.S0047.FiniteSixClosed46
import KiwiLean.S0047.FiniteSixClosed50
import KiwiLean.S0047.FiniteSixClosed56
import KiwiLean.S0047.FiniteSixClosed60
import KiwiLean.S0047.FiniteSixClosed62

/-! Six-row targets at every active degree from 26. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem finite_six_rows (s : Fin 49) (active : Active (stripIndex s))
    (large : 26 ≤ (stripIndex s).val+10)
    {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ)
    (height : μ.colLen 0 = 6) (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s) : Both (finiteSource (stripIndex s)) μ := by
  unfold Active at active
  unfold stripIndex at active large
  simp only at active large
  have cases : s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 30 ∨ s = 31 ∨ s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 40 ∨ s = 41 ∨ s = 42 ∨ s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show stripGap 10 = 4 by decide +kernel] at thin
    exact sixAt26 t height thin
  · rw [show stripGap 11 = 4 by decide +kernel] at thin
    exact sixAt27 t height thin
  · rw [show stripGap 12 = 6 by decide +kernel] at thin
    exact sixAt28 t height thin
  · rw [show stripGap 13 = 6 by decide +kernel] at thin
    exact sixAt29 t height thin
  · rw [show stripGap 14 = 2 by decide +kernel] at thin
    exact sixAt30 t height thin
  · rw [show stripGap 15 = 2 by decide +kernel] at thin
    exact sixAt31 t height thin
  · rw [show stripGap 16 = 2 by decide +kernel] at thin
    exact sixAt32 t height thin
  · rw [show stripGap 17 = 4 by decide +kernel] at thin
    exact sixAt33 t height thin
  · rw [show stripGap 18 = 4 by decide +kernel] at thin
    exact sixAt34 t height thin
  · rw [show stripGap 19 = 2 by decide +kernel] at thin
    exact sixAt35 t height thin
  · rw [show stripGap 21 = 6 by decide +kernel] at thin
    exact sixAt37 t height thin
  · rw [show stripGap 22 = 8 by decide +kernel] at thin
    exact sixAt38 t height thin
  · rw [show stripGap 23 = 9 by decide +kernel] at thin
    exact sixAt39 t height thin
  · rw [show stripGap 24 = 2 by decide +kernel] at thin
    exact sixAt40 t height thin
  · rw [show stripGap 25 = 2 by decide +kernel] at thin
    exact sixAt41 t height thin
  · rw [show stripGap 26 = 4 by decide +kernel] at thin
    exact sixAt42 t height thin
  · rw [show stripGap 27 = 4 by decide +kernel] at thin
    exact sixAt43 t height thin
  · rw [show stripGap 28 = 2 by decide +kernel] at thin
    exact sixAt44 t height thin
  · rw [show stripGap 30 = 6 by decide +kernel] at thin
    exact sixAt46 t height thin
  · rw [show stripGap 31 = 8 by decide +kernel] at thin
    exact sixAt47 t height thin
  · rw [show stripGap 32 = 6 by decide +kernel] at thin
    exact sixAt48 t height thin
  · rw [show stripGap 33 = 2 by decide +kernel] at thin
    exact sixAt49 t height thin
  · rw [show stripGap 34 = 8 by decide +kernel] at thin
    exact sixAt50 t height thin
  · rw [show stripGap 35 = 4 by decide +kernel] at thin
    exact sixAt51 t height thin
  · rw [show stripGap 36 = 2 by decide +kernel] at thin
    exact sixAt52 t height thin
  · rw [show stripGap 37 = 2 by decide +kernel] at thin
    exact sixAt53 t height thin
  · rw [show stripGap 38 = 8 by decide +kernel] at thin
    exact sixAt54 t height thin
  · rw [show stripGap 40 = 6 by decide +kernel] at thin
    exact sixAt56 t height thin
  · rw [show stripGap 41 = 6 by decide +kernel] at thin
    exact sixAt57 t height thin
  · rw [show stripGap 42 = 2 by decide +kernel] at thin
    exact sixAt58 t height thin
  · rw [show stripGap 43 = 8 by decide +kernel] at thin
    exact sixAt59 t height thin
  · rw [show stripGap 44 = 11 by decide +kernel] at thin
    exact sixAt60 t height thin
  · rw [show stripGap 45 = 10 by decide +kernel] at thin
    exact sixAt61 t height thin
  · rw [show stripGap 46 = 11 by decide +kernel] at thin
    exact sixAt62 t height thin
  · rw [show stripGap 47 = 2 by decide +kernel] at thin
    exact sixAt63 t height thin
  · rw [show stripGap 48 = 2 by decide +kernel] at thin
    exact sixAt64 t height thin

def SevenResidual (k : ℕ) : Prop :=
  ∀ s : Fin 49, k < (stripIndex s).val → Active (stripIndex s) →
    ∀ (a : Tableau ((stripIndex s).val+10) (finiteSource (stripIndex s)))
      {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ),
    ExteriorRequired μ → 7 ≤ μ.colLen 0 → μ.colLen 0 ≤ (stripIndex s).val+6 →
    μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s →
    (∀ p : Fin 23, triIndex p = stripIndex s → μ.rowLen 0 < max 2 (μ.rowLen 1)+triGap p) →
    ¬ HasShift (stripIndex s) μ → AvoidsRectangles (stripIndex s) μ →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false


attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem four_off_of_seven {k : ℕ} (start : 15 ≤ k) (rest : SevenResidual k) : FourOffResidual k := by
  intro s hi active a μ t req height tall thin small noShift noRect
  by_cases short : μ.colLen 0 = 6
  · have H := finite_six_rows s active (by omega) t short thin
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  exact rest s hi active a t req (by omega) tall thin small noShift noRect

theorem from_seven_twenty_five (rest : SevenResidual 15) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_four_off_25 (four_off_of_seven (by decide) rest) n hn

#print axioms finite_six_rows
#print axioms from_seven_twenty_five
end
end KiwiLean.S0047.FiniteCore
