import KiwiLean.R412.ThreePortHost
import KiwiLean.R412.ClusterLabels

/-!
# R412: counts after addition of ports and singleton tracks

The cap on the number of auxiliary graph vertices and physical
tiles is h, and even the full Cartesian track indexing scheme
fits the same b used by the forest and sheet bounds.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

variable [Fintype V] [Fintype E]

theorem peg_count (H : Diagram V E) (w : E → ℝ) (S : Finset E) :
    Fintype.card (H.Pegs w S) ≤ Fintype.card V + 3*Fintype.card E := by
  have hm : Fintype.card ↥(H.deleted w S) ≤ Fintype.card E := Fintype.card_subtype_le _
  have hn : Fintype.card (Long S) ≤ Fintype.card E := Fintype.card_subtype_le _
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  omega

theorem cluster_count (H : Diagram V E) (S : Finset E) :
    Fintype.card (Tripling.Cluster (H.Bases S) (Long S)) ≤ Fintype.card V + 2*Fintype.card E := by
  have hn : Fintype.card (Long S) ≤ Fintype.card E := Fintype.card_subtype_le _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  have := H.colors_le S
  omega

theorem track_cap (H : Diagram V E) (w : E → ℝ) (S : Finset E) {h : ℕ}
    (hh : Fintype.card V + 3*Fintype.card E ≤ h) :
    Fintype.card (((E × E × Bool) ⊕ H.Pegs w S) × Cells S) ≤ 1000*(h+1)^4 := by
  have he : Fintype.card E ≤ h := by omega
  have hu := (Incisions.tile_count S).trans (show 3*Fintype.card E ≤ h by omega)
  rw [Fintype.card_prod,Hair.track_count]
  calc
    _ ≤ (2*h^2+h)*h :=
      Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))
        ((H.peg_count w S).trans hh)) hu
    _ ≤ 1000*(h+1)^4 := by
      nlinarith [Nat.zero_le (h^3),Nat.zero_le (h^2)]

end Diagram
end KiwiLean.R412.Routing
