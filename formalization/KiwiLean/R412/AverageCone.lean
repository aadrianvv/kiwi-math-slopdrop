import KiwiLean.R412.AverageLayers
import KiwiLean.R412.AverageMass

/-!
# R412: the excess-length cones

In the unclaimed outer part, use graph distance from a new seed z
minus progress away from the original root. This potential increases
by at most two on a step. Along any outward shortest-path step it
cannot increase. Consequently removing a cone preserves predecessors
for every remaining vertex, and every new cone attaches directly to
the core rather than to a previously selected cone.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Stretch.Cone.Layer
variable {X J : Type*} {G : SimpleGraph X} {o x y z : X} {S U : Finset X} {R t : ℕ}
  (L : Layer G S o R)

def wedge (U : Finset X) (z : X) (j : ℕ) :=
  U.filter fun x => (portion G U).Reachable x z ∧
    (portion G U).dist x z + L.rank z ≤ L.rank x + 2*j

lemma mem_wedge {j : ℕ} : x ∈ L.wedge U z j ↔ x ∈ U ∧ (portion G U).Reachable x z ∧
    (portion G U).dist x z + L.rank z ≤ L.rank x + 2*j := mem_filter

lemma wedge_sub (U : Finset X) (z : X) (j : ℕ) : L.wedge U z j ⊆ U := filter_subset _ _

lemma seed (hz : z ∈ U) (j : ℕ) : z ∈ L.wedge U z j :=
  L.mem_wedge.mpr ⟨hz,.rfl,by rw [dist_self]; omega⟩

lemma wedge_mono (U : Finset X) (z : X) (j : ℕ) :
    L.wedge U z j ⊆ L.wedge U z (j+1) := by
  intro x hx
  obtain ⟨h,hc,he⟩ := L.mem_wedge.mp hx
  exact L.mem_wedge.mpr ⟨h,hc,by omega⟩

variable {L} (H : L.Remainder t U)

include H in
lemma Remainder.grow (z : X) (j : ℕ) (x : X) (hx : x ∈ L.wedge U z j) (y : X)
    (hy : y ∈ U) (ha : G.Adj x y) : y ∈ L.wedge U z (j+1) := by
  obtain ⟨h,hc,he⟩ := L.mem_wedge.mp hx
  have hp : (portion G U).Adj y x := ⟨hy,h,ha.symm⟩
  have hs := L.step x (H.subset h) y (H.subset hy) ha
  have hd := one_step z hp
  exact L.mem_wedge.mpr ⟨hy,hp.reachable.trans hc,by omega⟩

include H in
lemma Remainder.peel (z : X) (j : ℕ) : L.Remainder t (U \ L.wedge U z j) := by
  refine ⟨sdiff_subset.trans H.subset,fun x hx => H.above x (mem_sdiff.mp hx).1,?_⟩
  intro x hx
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
  obtain ⟨y,hy,ha,he⟩ := H.prev _ hu
  refine ⟨y,mem_union.mpr ?_,ha,he⟩
  rcases mem_union.mp hy with h|h
  · exact .inl h
  refine .inr (mem_sdiff.mpr ⟨h,fun hw => hn ?_⟩)
  obtain ⟨_,hc,hd⟩ := L.mem_wedge.mp hw
  have hp : (portion G U).Adj x y := ⟨hu,h,ha⟩
  have hs := one_step z hp
  exact L.mem_wedge.mpr ⟨hu,hp.reachable.trans hc,by omega⟩

def Remainder.child (hz : z ∈ U) (j : ℕ) :
    Layer G (L.wedge U z j) z (R + 2*j - L.rank z) where
  rank x := (portion G U).dist x z
  root := L.seed hz _
  zero := dist_self
  cap x hx := by
    obtain ⟨h,_,he⟩ := L.mem_wedge.mp hx
    have := L.cap _ (H.subset h)
    omega
  step x hx y hy ha := one_step z (show (portion G U).Adj x y from
    ⟨L.wedge_sub _ _ _ hx,L.wedge_sub _ _ _ hy,ha⟩)
  prev x hx hne := by
    obtain ⟨h,hc,he⟩ := L.mem_wedge.mp hx
    obtain ⟨y,ha,hy,hd⟩ := walk_parent hc hne
    obtain ⟨_,hu,hxy⟩ := ha
    have := L.step _ (H.subset h) _ (H.subset hu) hxy
    exact ⟨y,L.mem_wedge.mpr ⟨hu,hy,by omega⟩,hxy,hd⟩

variable [Fintype J] (E : Edges G J) {k d : ℕ}

include H in
lemma Remainder.sparse_wedge (hk : 2 * Fintype.card J + 1 < 2^k) (hd : 0 < d) (z : X) :
    ∃ i < k*d, d * boundary E U (L.wedge U z i) ≤ volume E (L.wedge U z i) :=
  sparse_cut E hk hd _ (L.wedge_mono U z) (H.grow z)

lemma sparse_core (L : Layer G S o R) (hk : 2 * Fintype.card J + 1 < 2^k) (hd : 0 < d) :
    ∃ i < k*d, d * boundary E S (L.core (R/2 + 2*i)) ≤ volume E (L.core (R/2 + 2*i)) := by
  refine sparse_cut E hk hd (fun i => L.core (R/2 + 2*i)) ?_ ?_
  · intro j x hx
    obtain ⟨h,he⟩ := L.mem_core.mp hx
    exact L.mem_core.mpr ⟨h,by omega⟩
  intro j x hx y hy ha
  obtain ⟨h,he⟩ := L.mem_core.mp hx
  have := L.step y hy x h ha.symm
  exact L.mem_core.mpr ⟨hy,by omega⟩

#print axioms Remainder.peel
#print axioms Remainder.child
#print axioms Remainder.sparse_wedge
#print axioms sparse_core
end KiwiLean.R412.Stretch.Cone.Layer
