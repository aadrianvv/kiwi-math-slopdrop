import KiwiLean.S0047.FiniteFourPaths
import KiwiLean.S0047.FiniteCutAtomsSmall

/-! Explicit signed paths for the exceptional nearly rectangular targets. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem path23x7754 : Both (rowsShape (finiteSourceRows 13)) (four 7 7 5 4) := by
  have h0 := atom3221_3311
  have h1 := four_join (w:=[7,5,2,1]) h0 ⟨true,atom421_2221 true⟩ (by decide) (by decide +kernel)
  have h2 := four_join (w:=(finiteSourceRows 13)) h1 atom431_2222 (by decide) (by decide +kernel)
  exact h2

theorem path23x8555 : Both (rowsShape (finiteSourceRows 13)) (four 8 5 5 5) := by
  have h0 := atom421_4111
  have h1 := four_join (w:=[7,5,2,1]) h0 atom3221_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=(finiteSourceRows 13)) h1 atom431_2222 (by decide) (by decide +kernel)
  exact h2

theorem path23x7655 : Both (rowsShape (finiteSourceRows 13)) (four 7 6 5 5) := by
  have h0 := atom421_3211
  have h1 := four_join (w:=[7,5,2,1]) h0 atom3221_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=(finiteSourceRows 13)) h1 atom431_2222 (by decide) (by decide +kernel)
  exact h2

theorem path23x6665 : Both (rowsShape (finiteSourceRows 13)) (four 6 6 6 5) := by
  have h0 := atom421_2221
  have h1 := four_join (w:=[7,5,2,1]) h0 atom3221_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=(finiteSourceRows 13)) h1 atom431_2222 (by decide) (by decide +kernel)
  exact h2

theorem path24x7755 : Both (rowsShape (finiteSourceRows 14)) (four 7 7 5 5) := by
  have h0 := atom3311_3311
  have h1 := four_join (w:=[7,4,4,1]) h0 atom431_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=(finiteSourceRows 14)) h1 atom521_2222 (by decide) (by decide +kernel)
  exact h2

theorem path24x7665 : Both (rowsShape (finiteSourceRows 14)) (four 7 6 6 5) := by
  have h0 := atom3311_3221
  have h1 := four_join (w:=[7,4,4,1]) h0 atom431_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=(finiteSourceRows 14)) h1 atom521_2222 (by decide) (by decide +kernel)
  exact h2

theorem path24x6666 : Both (rowsShape (finiteSourceRows 14)) (four 6 6 6 6) := by
  have h0 := atom53211_3333
  have h1 := four_join (w:=[7,5,2,1,1]) h0 atom22_1111 (by decide) (by decide +kernel)
  have h2 := four_join (w:=(finiteSourceRows 14)) h1 atom44_2222 (by decide) (by decide +kernel)
  exact h2

theorem path26x8666 : Both (rowsShape (finiteSourceRows 16)) (four 8 6 6 6) := by
  have h0 := atom541_4222
  have h1 := four_join (w:=[5,4,4,4,1]) h0 atom44_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=[7,6,4,4,1]) h1 atom22_1111 (by decide) (by decide +kernel)
  have h3 := four_join (w:=(finiteSourceRows 16)) h2 atom22_1111 (by decide) (by decide +kernel)
  exact h3

theorem path26x7766 : Both (rowsShape (finiteSourceRows 16)) (four 7 7 6 6) := by
  have h0 := atom541_3322
  have h1 := four_join (w:=[5,4,4,4,1]) h0 atom44_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=[7,6,4,4,1]) h1 atom22_1111 (by decide) (by decide +kernel)
  have h3 := four_join (w:=(finiteSourceRows 16)) h2 atom22_1111 (by decide) (by decide +kernel)
  exact h3

theorem path28x10666 : Both (rowsShape (finiteSourceRows 18)) (four 10 6 6 6) := by
  have h0 := four_upper
  have h1 := four_join (w:=[3,3,3,2,1]) h0 atom33_3111 (by decide) (by decide +kernel)
  have h2 := four_join (w:=[7,6,5,2]) h1 atom44_2222 (by decide) (by decide +kernel)
  have h3 := four_join (w:=(finiteSourceRows 18)) h2 atom431_2222 (by decide) (by decide +kernel)
  exact h3

theorem path28x9766 : Both (rowsShape (finiteSourceRows 18)) (four 9 7 6 6) := by
  have h0 := atom331_3211
  have h1 := four_join (w:=[3,3,3,2,1]) h0 atom32_2111 (by decide) (by decide +kernel)
  have h2 := four_join (w:=[7,6,5,2]) h1 atom44_2222 (by decide) (by decide +kernel)
  have h3 := four_join (w:=(finiteSourceRows 18)) h2 atom431_2222 (by decide) (by decide +kernel)
  exact h3

theorem path28x8866 : Both (rowsShape (finiteSourceRows 18)) (four 8 8 6 6) := by
  have h0 := atom433_3322
  have h1 := four_join (w:=[7,6,5,2]) h0 atom4321_3322 (by decide) (by decide +kernel)
  have h2 := four_join (w:=(finiteSourceRows 18)) h1 atom431_2222 (by decide) (by decide +kernel)
  exact h2

theorem path28x8776 : Both (rowsShape (finiteSourceRows 18)) (four 8 7 7 6) := by
  have h0 := atom431_3221
  have h1 := four_join (w:=[4,4,4,3,1]) h0 atom44_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=[7,6,4,3]) h1 atom22_1111 (by decide) (by decide +kernel)
  have h3 := four_join (w:=(finiteSourceRows 18)) h2 atom521_2222 (by decide) (by decide +kernel)
  exact h3

theorem path28x7777 : Both (rowsShape (finiteSourceRows 18)) (four 7 7 7 7) := by
  have h0 := atom4431_3333
  have h1 := four_join (w:=[7,6,5,2]) h0 atom332_2222 (by decide) (by decide +kernel)
  have h2 := four_join (w:=(finiteSourceRows 18)) h1 atom431_2222 (by decide) (by decide +kernel)
  exact h2

#print axioms path28x7777
end
end KiwiLean.S0047.FiniteCore
