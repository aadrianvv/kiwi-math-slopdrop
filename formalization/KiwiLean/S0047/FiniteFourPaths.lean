import KiwiLean.S0047.FiniteFourSmallAtoms
import KiwiLean.S0047.FiniteFourMiddleAtoms

/-! Explicit signed paths for the exceptional nearly rectangular targets. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem path25 : Both (rowsShape (finiteSourceRows 15)) (four 7 6 6 6) := by
  have h0 := atom32211_3222
  have h1 := four_join (w:=[8,5,2,1,1]) h0 atom521_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=(finiteSourceRows 15)) h1 atom431_2222 (by decide) (by decide +kernel)
  exact h2

theorem path29 : Both (rowsShape (finiteSourceRows 19)) (four 8 7 7 7) := by
  have h0 := atom5211_3222
  have h1 := four_join (w:=[5,4,4,2,1,1]) h0 atom44_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=[8,6,3,3,1]) h1 atom22_1111 (by decide) (by decide +kernel)
  have h3 := four_join (w:=(finiteSourceRows 19)) h2 atom521_2222 (by decide) (by decide +kernel)
  exact h3

theorem path30 : Both (rowsShape (finiteSourceRows 20)) (four 8 8 7 7) := by
  have h0 := four_lower
  have h1 := four_join (w:=[5,4,3,2]) h0 atom44_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=[8,6,5,2,1]) h1 atom3311_2222 (by decide) (by decide +kernel)
  have h3 := four_join (w:=(finiteSourceRows 20)) h2 atom431_2222 (by decide) (by decide +kernel)
  exact h3

theorem path37 : Both (rowsShape (finiteSourceRows 27)) (four 10 9 9 9) := by
  have h0 := atom42111_3222
  have h1 := four_join (w:=[7,4,1,1]) h0 atom22_1111 (by decide) (by decide +kernel)
  have h2 := four_join (w:=[7,4,4,3,1,1,1]) h1 atom431_2222 (by decide) (by decide +kernel)
  have h3 := four_join (w:=[10,7,6,3,1,1,1]) h2 atom332_2222 (by decide) (by decide +kernel)
  have h4 := four_join (w:=(finiteSourceRows 27)) h3 atom332_2222 (by decide) (by decide +kernel)
  exact h4

theorem path39 : Both (rowsShape (finiteSourceRows 29)) (four 10 10 10 9) := by
  have h0 := atom421_2221
  have h1 := four_join (w:=[6,5,3,1]) h0 atom332_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=[6,5,5,4,2,1]) h1 atom44_2222 (by decide) (by decide +kernel)
  have h3 := four_join (w:=[9,7,6,5,3,1]) h2 atom431_2222 (by decide) (by decide +kernel)
  have h4 := four_join (w:=(finiteSourceRows 29)) h3 atom521_2222 (by decide) (by decide +kernel)
  exact h4

theorem path43 : Both (rowsShape (finiteSourceRows 33)) (four 11 11 11 10) := by
  have h0 := atom4421_3332
  have h1 := four_join (w:=[4,4,4,3,2,1,1]) h0 atom431_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=[10,8,6,3]) h1 atom332_2222 (by decide) (by decide +kernel)
  have h3 := four_join (w:=[10,8,6,5,3,2,1]) h2 atom521_2222 (by decide) (by decide +kernel)
  have h4 := four_join (w:=(finiteSourceRows 33)) h3 atom521_2222 (by decide) (by decide +kernel)
  exact h4

#print axioms path43
end
end KiwiLean.S0047.FiniteCore
