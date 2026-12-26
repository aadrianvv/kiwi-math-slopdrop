import KiwiLean.S0047.FiniteRoutes48Part2

namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def routeTable48 : List (List ℕ) :=
  routeTable48Part0 ++
  (routeTable48Part1 ++
  (routeTable48Part2))

theorem routeTable48_valid : ∀ w ∈ routeTable48, Reach 38 w := by
  intro w h
  simp only [routeTable48,List.mem_append] at h
  rcases h with h | h
  · exact routeTable48Part0_valid w h
  rcases h with h | h
  · exact routeTable48Part1_valid w h
  exact routeTable48Part2_valid w h

#print axioms routeTable48_valid
end
end KiwiLean.S0047.FiniteCore
