import KiwiLean.S0047.FiniteRouteInduction
import KiwiLean.S0047.FiniteRoutes27
import KiwiLean.S0047.FiniteRoutes28
import KiwiLean.S0047.FiniteRoutes29
import KiwiLean.S0047.FiniteRoutes30
import KiwiLean.S0047.FiniteRoutes31
import KiwiLean.S0047.FiniteRoutes32
import KiwiLean.S0047.FiniteRoutes33
import KiwiLean.S0047.FiniteRoutes34
import KiwiLean.S0047.FiniteRoutes35
import KiwiLean.S0047.FiniteRoutes37
import KiwiLean.S0047.FiniteRoutes38
import KiwiLean.S0047.FiniteRoutes39
import KiwiLean.S0047.FiniteRoutes40
import KiwiLean.S0047.FiniteRoutes41
import KiwiLean.S0047.FiniteRoutes42
import KiwiLean.S0047.FiniteRoutes43
import KiwiLean.S0047.FiniteRoutes44

/-! 1,342 column patterns in active degrees 27–44 can be restored by
a donor regardless of the total target height. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def routeCatalogue : List ((Fin 55) × List (List ℕ)) := [
  (17,routeTable27),
  (18,routeTable28),
  (19,routeTable29),
  (20,routeTable30),
  (21,routeTable31),
  (22,routeTable32),
  (23,routeTable33),
  (24,routeTable34),
  (25,routeTable35),
  (27,routeTable37),
  (28,routeTable38),
  (29,routeTable39),
  (30,routeTable40),
  (31,routeTable41),
  (32,routeTable42),
  (33,routeTable43),
  (34,routeTable44)]

theorem route_count : (routeCatalogue.map (fun v => v.2.length)).sum = 1342 := by decide +kernel

theorem route_catalogue_valid : ∀ t ∈ routeCatalogue, ∀ w ∈ t.2, Reach t.1 w := by
  simp only [routeCatalogue,List.forall_mem_cons]
  exact ⟨routeTable27_valid,
    routeTable28_valid,
    routeTable29_valid,
    routeTable30_valid,
    routeTable31_valid,
    routeTable32_valid,
    routeTable33_valid,
    routeTable34_valid,
    routeTable35_valid,
    routeTable37_valid,
    routeTable38_valid,
    routeTable39_valid,
    routeTable40_valid,
    routeTable41_valid,
    routeTable42_valid,
    routeTable43_valid,
    routeTable44_valid,by simp⟩

def AvoidsRoutes (i : Fin 55) (μ : YoungDiagram) : Prop :=
  ∀ W, (i,W) ∈ routeCatalogue → ∀ w ∈ W, ¬ patternFits w μ.rowLens

theorem avoids_of_no_route {i : Fin 55} {μ : YoungDiagram} (H : ¬ HasRoute i μ) : AvoidsRoutes i μ := by
  intro W hit w hw fit
  exact H ⟨w,route_catalogue_valid (i,W) hit w hw,pattern_removable fit⟩

#print axioms route_count
#print axioms avoids_of_no_route
end
end KiwiLean.S0047.FiniteCore
