import KiwiLean.S0047.EnlargedWideOptimal
import KiwiLean.S0047.StaircaseComplete

/-! Both actual signs for the whole wide region of every enlarged
source of staircase index at least eight, including critical-width hooks. -/
namespace KiwiLean.S0047.Shape
open OAI.Saxl
noncomputable section
theorem enlarged_all_wide {m b s:ℕ} (hm:8≤m) (hs:1≤s) (rp:0<2*b+s-1) (μ:YoungDiagram)
    (deg:μ.card=(enlarged m b s (by omega) hs).card)
    (room:μ.rowLen 1+2*(2*b+s-1)≤μ.rowLen 0)
    (wide:2+2*(2*b+s-1)≤μ.rowLen 0) (nonexceptional:0<μ.rowLen 2 ∨ 3≤μ.rowLen 1) :
    Both (enlarged m b s (by omega) hs) μ :=
  wide_of_optimal (by omega) hs (staircase_complete hm) rp μ deg room wide nonexceptional
#print axioms enlarged_all_wide
end
end KiwiLean.S0047.Shape
