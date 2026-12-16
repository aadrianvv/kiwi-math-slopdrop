import KiwiLean.R412.HaloObservableTrace
import KiwiLean.R412.HaloBFS

/-! The halo route checked by the proof is computed by the same
deterministic finite parent table as the emitted vertex list. -/

set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Routing
open Stretch.Cone.Run Markers
variable {X : Type*} [Fintype X] [DecidableEq X]

def haloTrace (g : Adj X) (C : Finset X) (r : ℕ) (l : List X) (o x : X) (t : ℕ) :=
  trace (haloGraph g C r) l o t x

theorem haloTrace_shortest {g : Adj X} {G : SimpleGraph X} (H : Represents g G)
    (C : Finset X) (r : ℕ) {l : List X} (hl : ∀ x : X, x ∈ l) {x o : X}
    (hr : (halo G (C : Set X) (r:ℝ)).Reachable x o) :
    ∃ p : (halo G (C : Set X) (r:ℝ)).Walk x o,
      p.length = (halo G (C : Set X) (r:ℝ)).dist x o ∧
        ∀ t ≤ p.length, p.getVert t = haloTrace g C r l o x t :=
  (halo_represents H C r).trace_shortest hl hr

def haloTraceList (g : Adj X) (C : Finset X) (r : ℕ) (l : List X) (o x : X) : List X :=
  (List.range (rank (haloGraph g C r) o x+1)).map (haloTrace g C r l o x)

theorem haloTraceList_shortest {g : Adj X} {G : SimpleGraph X} (H : Represents g G)
    (C : Finset X) (r : ℕ) {l : List X} (hl : ∀ x : X, x ∈ l) {x o : X}
    (hr : (halo G (C : Set X) (r:ℝ)).Reachable x o) :
    ∃ p : (halo G (C : Set X) (r:ℝ)).Walk x o,
      p.length = (halo G (C : Set X) (r:ℝ)).dist x o ∧
        (List.range (p.length+1)).map p.getVert = haloTraceList g C r l o x := by
  obtain ⟨p,hp,h⟩ := haloTrace_shortest H C r hl hr
  refine ⟨p,hp,?_⟩
  rw [haloTraceList,(halo_represents H C r).dist_eq,← hp]
  exact List.map_congr_left fun i hi => h i (by have := List.mem_range.mp hi; omega)

#print axioms haloTraceList_shortest
#print axioms haloTrace_shortest
end KiwiLean.R412.Routing
