import KiwiLean.R412.TileForest
import KiwiLean.R412.ThreePortHost
import KiwiLean.R412.ClusterLabels

/-!
# R412: the exact fibres of the auxiliary colour map

The auxiliary colour equality test identifies precisely one
connected component of the physical short forest. The markers'
two internal cut vertices are singleton clusters, as required
even when the two original ends had the same colour.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Diagram

variable {V E : Type*} {S : Finset E}

namespace Posts

variable {H : Diagram V E} {w : E → ℝ}

theorem connected [Fintype E] (hc : H.Whole) (w : E → ℝ) (S : Finset E) : (graph H w S).Whole :=
  Incisions.connected _ (hc.stub w S) _

theorem forest (H : Diagram V E) (w : E → ℝ) (S : Finset E) :
    (graph H w S).Forest (Incisions.intact S) :=
  Incisions.forest _ (H.short_forest w S)

theorem precise {Y : Type*} [MetricSpace Y] (H : Diagram V E)
    (O : Adaptive.Host Y E) (S : Finset E) (u v : H.Pegs O.length S) :
    (H.shades S).peg u = (H.shades S).peg v ↔
      (graph H O.length S).Linked (Incisions.intact S) u v := by
  let D := H.deleted O.length S
  let K := H.stub D
  rcases u with u|u <;> rcases v with v|v
  · rw [graph,Incisions.intact_iff,← H.true_cluster]
    exact ⟨fun h => Sum.inl.inj h,fun h => congrArg Sum.inl h⟩
  · exact iff_of_false (by intro h; cases h) (Incisions.across K u v)
  · exact iff_of_false (by intro h; cases h) fun h => Incisions.across K v u h.symm
  rw [graph,Incisions.private_iff]
  exact ⟨fun h => Sum.inr.inj h,fun h => congrArg Sum.inr h⟩

theorem peg_onto {Y : Type*} [MetricSpace Y] (H : Diagram V E)
    (O : Adaptive.Host Y E) (S : Finset E) :
    Function.Surjective ((H.shades S).peg (O := O)) := by
  rintro (c|c)
  · obtain ⟨x,rfl⟩ := H.paint_onto S c
    exact ⟨.inl (.inl x),rfl⟩
  exact ⟨.inr c,rfl⟩

end Posts
end KiwiLean.R412.Routing.Diagram
