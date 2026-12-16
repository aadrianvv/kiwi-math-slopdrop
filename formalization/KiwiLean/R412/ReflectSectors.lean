import KiwiLean.R412.SocketOrientation

/-!
# R412: orientation does not change the sector stars

Reversing arbitrary edges leaves the fibre and star predicates
unchanged. The oriented long-link uniqueness condition still
holds in both orientations.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a : Y}

namespace Sectors

variable (P : H.Sectors S C) (b : E → Bool)

def turn : (H.turn b).Sectors S C where
  tag := P.tag
  fibre u v := (P.fibre u v).trans (turn_linked b).symm
  forest e he hh := by
    have hu := (turn_linked b).mp hh
    cases hm : b e
    · exact P.forest e he (by simpa only [Diagram.turn,hm,Bool.false_eq_true,ite_false] using hu)
    exact P.forest e he ((show H.Linked (S.erase e) (H.dst e) (H.src e) from by
      simpa only [Diagram.turn,hm,ite_true] using hu).symm)
  outside e he := by
    cases h : b e
    · simpa only [Diagram.turn,h,Bool.false_eq_true,ite_false] using P.outside e he
    simpa only [Diagram.turn,h,ite_true] using (P.outside e he).symm
  unique e he f hf h := by
    apply P.unique e he f hf
    cases h₁ : b e <;> cases h₂ : b f <;>
      simp only [Diagram.turn,h₁,h₂,Bool.false_eq_true,ite_false,ite_true] at h <;> tauto

theorem turn_node {c : C} : (P.turn b).atNode c e ↔ P.atNode c e := by
  cases h : b e <;> simp [atNode,turn,Diagram.turn,h,or_comm]

theorem turn_star [Fintype E] (c : C) : (P.turn b).star c = P.star c := by
  ext
  rw [mem_star,mem_star,turn_node]

end Sectors
end Diagram
end KiwiLean.R412.Routing
