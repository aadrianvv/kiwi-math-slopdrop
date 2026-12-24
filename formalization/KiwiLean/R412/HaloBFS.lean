import KiwiLean.R412.HaloProjection
import KiwiLean.R412.ConeDistance

/-!
# R412: the executable halo distance table

Obtain the halo by thresholding ordinary BFS distances to
the core. After masking edges, invoke the very same finite BFS
on the masked graph. The integer output, including its values
at clamped arguments, represents the actual local metric.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset

namespace KiwiLean.R412.Routing
open Stretch.Cone.Run Markers

variable {X : Type*} [Fintype X] [DecidableEq X] (g : Adj X)
  (C : Finset X) (r : ℕ)

def neighborhood : Finset X :=
  univ.filter fun x => ∃ a ∈ C, rank g a x ≤ r

def haloGraph := restrict g (neighborhood g C r)

def haloTable (a x y : X) :=
  rank (haloGraph g C r) (if y ∈ C then y else a) (if x ∈ C then x else a)

variable {G : SimpleGraph X} {g C r} (H : Represents g G) {D R : ℝ} (A : HaloAxis G D R)

include H

theorem mem_neighborhood (x : X) :
    x ∈ neighborhood g C r ↔ inside G (C : Set X) (r:ℝ) x := by
  simp only [neighborhood,mem_filter,mem_univ,true_and,H.dist_eq,inside,Finset.mem_coe,gd]
  exact ⟨fun ⟨a,ha,hh⟩ => ⟨a,ha,by exact_mod_cast hh⟩,
    fun ⟨a,ha,hh⟩ => ⟨a,ha,by exact_mod_cast hh⟩⟩

theorem halo_represents (C : Finset X) (r : ℕ) :
    Represents (haloGraph g C r) (halo G (C : Set X) (r:ℝ)) := by
  intro x y
  rw [haloGraph,Stretch.Cone.Run.restrict,decide_eq_true_eq,mem_neighborhood H,mem_neighborhood H,H x y]
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

theorem halo_computes (hc : (C : Set X) = A.core) (hr : (r:ℝ) = R) (x y : X) :
    (haloTable g C r A.left x y:ℝ) = pdist A.metric x y := by
  have hh (z : X) : (if z ∈ C then z else A.left) = A.pin z := by
    change _ = clampCore A.core A.left z
    rw [clampCore,← hc]
    by_cases hz : z ∈ C <;> simp [hz]
  rw [haloTable,hh,hh,(halo_represents H C r).dist_eq,hc,hr]
  rfl

end KiwiLean.R412.Routing
