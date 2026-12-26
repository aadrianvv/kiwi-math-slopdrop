import KiwiLean.S0047.FinitePrefixDonor
import KiwiLean.S0047.FiniteRoutes46
import KiwiLean.S0047.FiniteOff25
import KiwiLean.S0047.FiniteTwentyEight
import KiwiLean.S0047.FiniteThirty
import KiwiLean.S0047.FiniteThirtyTwo
import KiwiLean.S0047.FiniteForty

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000

theorem limits : ∀ w ∈ routeTable46, 36 ≤ 15+w.sum ∨ 36 = 18+w.sum ∨
    36 = 20+w.sum ∨ 36 = 22+w.sum ∨ 36 = 28+w.sum ∨ 36 = 30+w.sum := by decide +kernel

attribute [local irreducible] finiteSource signedMultiplicity in
theorem support : ∀ w ∈ routeTable46, ∀ {μ : YoungDiagram}, Tableau 46 μ →
      Removable (columnShape w) μ → Both (finiteSource 36) μ := by
  intro w hw μ t rem
  refine routed_of_weight (i:=36) ?_ t (routeTable46_valid w hw) rem
  intro j lo size
  have H := limits w hw
  change j.val+w.sum = 36 at size
  by_cases small : j.val ≤ 15
  · exact base25 j lo small
  rcases (by omega : j=18 ∨ j=20 ∨ j=22 ∨ j=28 ∨ j=30) with rfl|rfl|rfl|rfl|rfl
  · exact degree_28_optimal
  · exact Seven.degree_30_optimal
  · exact ThirtyTwo.degree_32_optimal
  · exact Eight.degree_38_optimal
  exact Eight.Two.degree_40_optimal

#print axioms support
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
