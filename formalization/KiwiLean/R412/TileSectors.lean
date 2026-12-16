import KiwiLean.R412.Sectors
import KiwiLean.R412.TileClusters

/-!
# R412: the physical tripartition gives a sector system

The head and tail colours of each physical long edge are
exactly its two ordered incidence labels. Simplicity follows
from the tripling lemma, also for original loops and parallel
edges. These checks do not assume simplicity as input.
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
  {u v : V} {s t : ℝ} {a b : Y}

namespace Posts

theorem outside_intact {i : Cells S} (hi : i ∉ Incisions.intact S) :
    ∃ l : Tripling.Seam (Long S), i = .inr l := by
  rcases i with a|l
  · exact (hi (Incisions.mem_intact a)).elim
  exact ⟨l,rfl⟩

theorem long_tile (l : Tripling.Seam (Long S)) : (.inr l : Cells S) ∉ Incisions.intact S := by
  intro hh
  obtain ⟨a,h⟩ := Incisions.intact_mem hh
  cases h

theorem tile_port (H : Diagram V E) (O : Host Y E) (S : Finset E)
    (l : Tripling.Seam (Long S)) :
    (H.shades S).peg ((graph H O.length S).src (.inr l)) =
      Tripling.side (H.shades S).links l false ∧
    (H.shades S).peg ((graph H O.length S).dst (.inr l)) =
      Tripling.side (H.shades S).links l true := by
  rw [(ends_long H O.length S l).1,(ends_long H O.length S l).2]
  exact ⟨(H.shades S).port (l,false),(H.shades S).port (l,true)⟩

def sectors (H : Diagram V E) (O : Host Y E) (S : Finset E) :
    (graph H O.length S).Sectors (Incisions.intact S) (Tripling.Cluster (H.Bases S) (Long S)) where
  tag := (H.shades S).peg
  fibre := precise H O S
  forest := forest H O.length S
  outside e he := by
    obtain ⟨l,rfl⟩ := outside_intact he
    rw [(tile_port H O S l).1,(tile_port H O S l).2]
    exact Tripling.no_loop _ l false
  unique e he f hf h := by
    obtain ⟨l,rfl⟩ := outside_intact he
    obtain ⟨m,rfl⟩ := outside_intact hf
    rw [(tile_port H O S l).1,(tile_port H O S l).2,
      (tile_port H O S m).1,(tile_port H O S m).2] at h
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact congrArg Sum.inr (congrArg Prod.fst
        (Tripling.simple (H.shades S).links (l,false) (m,false) h₁ h₂))
    exact congrArg Sum.inr (congrArg Prod.fst
      (Tripling.simple (H.shades S).links (l,false) (m,true) h₁ h₂))

end Posts
end Diagram
end KiwiLean.R412.Routing
