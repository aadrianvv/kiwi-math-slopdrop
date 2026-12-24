import KiwiLean.R412.TileRun
import KiwiLean.R412.ReflectTerrain
import KiwiLean.R412.Grounded

/-!
# R412: the oriented graph for the active course search

The reflected arms retain the physical tracks and all graph
information. The number of tiles never falls below the number
of original used pieces, so the two-piece normalization of the
used host suffices for the internal start rule.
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

namespace Diagram.Posts

open Spread

variable {G : SimpleGraph X} {H : Diagram V E} {w : E → ℝ} {S : Finset E}

theorem count_min [Fintype E] (S : Finset E) : Fintype.card E ≤ Fintype.card (Cells S) := by
  have ht := Fintype.card_subtype_compl (fun e => e ∈ S)
  change Fintype.card (Long S) = Fintype.card E - Fintype.card ↥S at ht
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ht]
  omega

namespace Run

variable {n : ℕ} {d r : ℝ} (P : Run G H w S n d r Z)

theorem full : Function.Surjective P.area.sectors.tag := by
  rintro (c|c)
  · obtain ⟨v,rfl⟩ := H.paint_onto S c
    exact ⟨.inl (.inl v),P.labels _⟩
  exact ⟨.inr c,P.labels _⟩

variable [Fintype E]

def oriented := P.area.reorient (graph H w S).turnAtLeaf

def indexed : Tracks P.embedding (P.area.intrinsic.reorient (graph H w S).turnAtLeaf) d
    (TraceSlots H w S) :=
  P.area.intrinsic.orientTracks _ P.tracks

theorem grounded (hc : H.Whole) (he : 2 ≤ Fintype.card E) : P.oriented.Grounded := by
  have h₀ := he.trans (count_min S)
  have hk := Posts.connected hc w S
  refine ⟨P.ready.reorient _,turn_whole _ hk,Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (Cells S) by omega),?_,P.full,turn_first hk h₀⟩
  change Function.Injective P.area.port
  rw [P.port]
  exact Sum.inr_injective

theorem aux_iff (x : X ⊕ H.Pegs w S) :
    P.oriented.auxiliary x ↔ ∃ a : H.Pegs w S, Sum.inr a = x := by
  change (∃ a, P.area.port a = x) ↔ _
  rw [P.port]

end Run

end Diagram.Posts
end KiwiLean.R412.Routing
