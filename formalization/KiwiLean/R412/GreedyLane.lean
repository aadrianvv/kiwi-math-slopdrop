import KiwiLean.R412.RationalLane
import KiwiLean.R412.GreedyRun

/-!
# R412: the exposed greedy order preserves the drawing

Only vertex identifiers and a matrix of unweighted graph distances
are needed during ordering. Each group is adjacent to exactly the
same groups as in the existence proof, so the itinerary, traversal
and all endpoint constraints survive. The temporary tour budget is
multiplied by two, not by the number of bins.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace KiwiLean.R412.Routing
open Markers

variable {X E : Type*} [DecidableEq X] (L : Lane X) (d : X → X → ℕ)

def Lane.greedy := L.order (Greedy.order d)

variable {G : SimpleGraph X} [Fintype X] (hc : G.Connected) {L} {C : Course X}
    (h : L.Models C) {K U T : ℝ}

include hc h in
theorem Lane.Models.greedy
    (hk : ∀ i < C.n, ∃ l, (C.group i).Perm l ∧ variation G l ≤ K) :
    ∃ D : Course X, C.Reordered D ∧ D.order = L.greedy G.dist ∧
      ∀ i < D.n, variation G (D.group i) ≤ 2*K := by
  let f := fun i => Greedy.order G.dist (L.group i)
  have he (i : ℕ) : (C.group i).Perm (f i) :=
    (h.group i).trans (Greedy.order_spec hc _ (L.nodup i)).1.symm
  have hf (i : ℕ) (hi : i < C.n) : f i ≠ [] :=
    fun hnil => C.filled i hi ((he i).trans (List.Perm.of_eq hnil)).eq_nil
  refine ⟨⟨C.n,f,hf,C.pos⟩,⟨rfl,rfl,he⟩,?_,?_⟩
  · rw [Lane.greedy,Lane.order,h.count]
    rfl
  intro i hi
  obtain ⟨l,hl,hv⟩ := hk i hi
  exact ((Greedy.order_spec hc _ (L.nodup i)).2 l
    (hl.symm.trans (h.group i))).trans (by linarith)

include hc in
theorem greedy_routes {C : E → Course X}
    (R : RoutingData G C U T K) {L : E → Lane X} (hl : ∀ e, (L e).Models (C e)) :
    ∃ D : E → Course X, (∀ e, (C e).Reordered (D e)) ∧
      (∀ e, (D e).order = (L e).greedy G.dist) ∧ Nonempty (RoutingData G D U T (2*K)) := by
  have hD (e : E) := Lane.Models.greedy hc (hl e)
    (fun i hi => ⟨_,List.Perm.refl _,R.tour e i hi⟩)
  choose D he hh hv using hD
  exact ⟨D,he,hh,⟨⟨fun e => (he e).binned (R.binned e),fun e => (he e).traversal (R.crossed e),
    fun e => (he e).locality (R.inverse e),hv,fun e => (R.distinct e).perm (he e).order⟩⟩⟩

#print axioms greedy_routes
end KiwiLean.R412.Routing
