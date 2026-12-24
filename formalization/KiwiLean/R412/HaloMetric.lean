import KiwiLean.R412.BallTags
import KiwiLean.R412.ProjectionAxis

/-!
# R412: the finite halo of an edge support

An alternative to a universal cover. Retain the graph on the
vertices within R of the allowed support, leaving all others
isolated. Its shortest path distances can be read directly by
breadth-first search. They agree with the old distances at all
pairs in the support originally within R.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {X : Type*} {G : SimpleGraph X} {D R : ℝ} {a b x y z : X}

def inside (G : SimpleGraph X) (C : Set X) (R : ℝ) (x : X) :=
  ∃ z ∈ C, gd G x z ≤ R

def halo (G : SimpleGraph X) (C : Set X) (R : ℝ) : SimpleGraph X where
  Adj x y := G.Adj x y ∧ inside G C R x ∧ inside G C R y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

namespace halo

variable {C : Set X}

theorem le : halo G C R ≤ G := fun _ _ h => h.1

theorem retain (w : G.Walk x y) (hw : ∀ a ∈ w.support, inside G C R a) :
    ∃ p : (halo G C R).Walk x y, p.length = w.length := by
  induction w with
  | nil => exact ⟨.nil,rfl⟩
  | @cons a b c hab p ih =>
    rw [SimpleGraph.Walk.support_cons] at hw
    have hu := fun z hz => hw z (List.mem_cons_of_mem _ hz)
    obtain ⟨q,hq⟩ := ih hu
    have hh : (halo G C R).Adj a b := ⟨hab,hw a (by simp),hu _ p.start_mem_support⟩
    exact ⟨.cons hh q,congrArg Nat.succ hq⟩

theorem local_eq (h : G.Connected) (hx : x ∈ C) (hxy : gd G x y ≤ R) :
    (halo G C R).Reachable x y ∧ gd (halo G C R) x y = gd G x y := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist x y
  obtain ⟨q,hq⟩ := retain (R := R) (C := C) p (by
    intro z hz
    refine ⟨x,hx,?_⟩
    rw [gd_sym]
    have hn : 0 ≤ gd G z y := by unfold gd; positivity
    have he : (p.length:ℝ) = gd G x y := by rw [hp]; rfl
    linarith [support_dist p hz])
  have hr : (halo G C R).Reachable x y := ⟨q⟩
  refine ⟨hr,?_⟩
  unfold gd
  apply congrArg Nat.cast
  exact Nat.le_antisymm ((SimpleGraph.dist_le q).trans_eq (hq.trans hp)) (hr.dist_anti le)

end halo

/-- Extension constant off a subset. Its use is only to make
the distance function a genuine pseudometric on the whole type. -/
def clampCore (C : Set X) (a x : X) := if x ∈ C then x else a

theorem clampCore_mem {C : Set X} (ha : a ∈ C) (x : X) : clampCore C a x ∈ C := by
  unfold clampCore
  split <;> assumption

theorem clampCore_eq {C : Set X} (a : X) (hx : x ∈ C) : clampCore C a x = x :=
  ite_eq_left hx

@[instance_reducible] def coreMetric (G : SimpleGraph X) (C : Set X) (R : ℝ) (a : X)
    (ha : a ∈ C) (h : ∀ x ∈ C, (halo G C R).Reachable a x) : PseudoMetricSpace X where
  dist x y := gd (halo G C R) (clampCore C a x) (clampCore C a y)
  dist_self _ := gd_self _ _
  dist_comm _ _ := gd_sym _ _ _
  dist_triangle x y z := by
    have hm := (h _ (clampCore_mem ha x)).symm.trans (h _ (clampCore_mem ha y))
    unfold gd
    exact_mod_cast hm.dist_triangle_left (clampCore C a z)

end KiwiLean.R412.Routing
