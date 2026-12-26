import KiwiLean.S0047.FiniteRoutes50Part5

namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def routeTable50 : List (List ℕ) :=
  routeTable50Part0 ++
  (routeTable50Part1 ++
  (routeTable50Part2 ++
  (routeTable50Part3 ++
  (routeTable50Part4 ++
  (routeTable50Part5)))))

theorem routeTable50_valid : ∀ w ∈ routeTable50, Reach 40 w := by
  intro w h
  simp only [routeTable50,List.mem_append] at h
  rcases h with h | h
  · exact routeTable50Part0_valid w h
  rcases h with h | h
  · exact routeTable50Part1_valid w h
  rcases h with h | h
  · exact routeTable50Part2_valid w h
  rcases h with h | h
  · exact routeTable50Part3_valid w h
  rcases h with h | h
  · exact routeTable50Part4_valid w h
  exact routeTable50Part5_valid w h

#print axioms routeTable50_valid
end
end KiwiLean.S0047.FiniteCore
