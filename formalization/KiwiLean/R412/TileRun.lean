import KiwiLean.R412.TileRadius
import KiwiLean.R412.ThreePortSize
import KiwiLean.R412.OwnerCluster
import KiwiLean.R412.TileSchedule
import KiwiLean.R412.TerrainReady

/-!
# R412: the data returned by the topological search

Only the owners, seam marks, probes and one seed colour vary
over source vertices. The geometry is retained as a witness,
not as an oracle for the search: tags are reproduced on every
path from a common seed by scanning the guessed seams.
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

abbrev Palette (H : Diagram V E) (S : Finset E) :=
  Tripling.Cluster (H.Bases S) (Long S)

abbrev TraceSlots (H : Diagram V E) (w : E → ℝ) (S : Finset E) :=
  ((E × E × Bool) ⊕ H.Pegs w S) × Cells S

structure Run (G : SimpleGraph X) (H : Diagram V E) (w : E → ℝ)
    (S : Finset E) (n : ℕ) (d r : ℝ) (Z : Type*) [MetricSpace Z] where
  owner : H.Pegs w S → X
  sample : Tripling.Seam (Long S) → X
  probe : Tripling.Seam (Long S) → X
  target : Host Z (Cells S)
  embedding : Interpolation (Hair.graph G owner) Z
  tracks : Tracks embedding target d (TraceSlots H w S)
  area : (graph H w S).Terrain (Incisions.intact S) (Palette H S) target embedding d r
  ready : area.Ready
  port : area.port = Sum.inr
  labels : ∀ a, area.sectors.tag a =
    Sum.elim (fun v => .inl ((H.shades S).paint (H.home (H.deleted w S) v))) Sum.inr a
  passes : (Tripling.tests (H.shades S).links (Sum.inl ∘ sample) (Sum.inl ∘ probe)).Passes
    (Hair.graph G owner) n area.tag

namespace Run

variable {n : ℕ} {d r : ℝ} (P : Run G H w S n d r Z)

def marks := Tripling.tests (H.shades S).links
  ((Sum.inl : X → X ⊕ H.Pegs w S) ∘ P.sample) (Sum.inl ∘ P.probe)

theorem scan (l : List (Tripling.Seam (Long S))) (hl : ∀ s, s ∈ l)
    {x y : X ⊕ H.Pegs w S} (p : (Hair.graph G P.owner).Walk x y) :
    P.marks.label (Hair.graph G P.owner).dist n l p (P.area.tag x) = P.area.tag y :=
  P.marks.label_correct P.passes hl p

theorem recover [Fintype V] [Fintype E] [Fintype X]
    (l : List (Tripling.Seam (Long S))) (hl : ∀ s, s ∈ l) (x : X ⊕ H.Pegs w S) :
    ∃ p : ∀ y, (Hair.graph G P.owner).Walk x y,
      (∀ y, (p y).length < Fintype.card (X ⊕ H.Pegs w S)) ∧
        ∃ c : Palette H S, ∀ y,
          P.marks.label (Hair.graph G P.owner).dist n l (p y) c = P.area.tag y := by
  choose p hp using P.area.connected.exists_walk_length_eq_dist x
  exact ⟨p,fun y => ((p y).isPath_of_length_eq_dist (hp y)).length_lt,
    P.area.tag x,fun _ => P.scan l hl _⟩

end Run

end Diagram.Posts
end KiwiLean.R412.Routing
