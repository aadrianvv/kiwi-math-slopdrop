import KiwiLean.R412.AverageLayers

/-!
# R412: joining partial rooted trees on one ambient type

We need connectivity and an upper bound on the number of edges. At
the top level these imply acyclicity. In particular no walk in the
proof needs a cast from a graph on one subtype to a graph on another.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Stretch.Cone

variable {X : Type*} {G P Q : SimpleGraph X} {o x y z : X} {S U : Finset X}

structure Fit (G : SimpleGraph X) (S : Finset X) (o : X) (Q : SimpleGraph X) : Prop where
  sub : Q ≤ G
  root : o ∈ S
  reach : ∀ x ∈ S, Q.Reachable x o
  count : Nat.card Q.edgeSet + 1 ≤ S.card

lemma Fit.pair (H : Fit G S o Q) (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) :
    Q.Reachable x y := (H.reach x hx).trans (H.reach y hy).symm

lemma Fit.single (G : SimpleGraph X) (z : X) : Fit G {z} z ⊥ := by
  refine ⟨bot_le,mem_singleton_self _,?_,by simp⟩
  intro x hx
  rw [mem_singleton.mp hx]

theorem Fit.tree [Fintype X] (H : Fit G univ o Q) : Q.IsTree := by
  let _ : Nonempty X := ⟨o⟩
  have hc : Q.Connected := ⟨fun x y => H.pair _ (mem_univ _) _ (mem_univ _)⟩
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  simpa only [card_univ,Nat.card_eq_fintype_card] using H.count

def glue (P Q : SimpleGraph X) (y z : X) := P ⊔ Q ⊔ edge y z

lemma glue_left (P Q : SimpleGraph X) (y z : X) : P ≤ glue P Q y z :=
  le_sup_left.trans le_sup_left

lemma glue_right (P Q : SimpleGraph X) (y z : X) : Q ≤ glue P Q y z :=
  le_sup_right.trans le_sup_left

lemma glue_bridge (P Q : SimpleGraph X) (hne : z ≠ y) : (glue P Q y z).Adj z y :=
  (sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,hne⟩))

lemma glue_count (P Q : SimpleGraph X) (hne : z ≠ y) :
    Nat.card (glue P Q y z).edgeSet ≤ Nat.card P.edgeSet + Nat.card Q.edgeSet + 1 := by
  simp only [glue,edgeSet_sup,Nat.card_coe_set_eq,edgeSet_edge_of_ne hne.symm]
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_union_le _ _) ?_)
  simp

theorem Fit.join (A : Fit G S o P) (B : Fit G U z Q)
    (hd : Disjoint S U) (hy : y ∈ S) (ha : G.Adj z y) :
    Fit G (S ∪ U) o (glue P Q y z) := by
  refine ⟨sup_le (sup_le A.sub B.sub) (G.edge_le_iff.mpr (.inr ha.symm)),
    mem_union_left _ A.root,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact (A.reach _ h).mono (glue_left ..)
    exact ((B.reach _ h).mono (glue_right ..)).trans
      ((glue_bridge _ _ ha.ne).reachable.trans ((A.reach _ hy).mono (glue_left ..)))
  rw [card_union_of_disjoint hd]
  have := A.count
  have := B.count
  have := glue_count P Q ha.ne
  omega

lemma Fit.glue_dist (A : Fit G S o P) (B : Fit G U z Q)
    (hy : y ∈ S) (ha : G.Adj z y) (hx : x ∈ U) :
    (glue P Q y z).dist x o ≤ Q.dist x z + 1 + P.dist y o := by
  have hh := ((B.reach x hx).mono (glue_right P Q y z)).dist_triangle_left o
  have hz := one_step o (glue_bridge P Q ha.ne)
  have := (B.reach x hx).dist_anti (glue_right P Q y z)
  have := (A.reach y hy).dist_anti (glue_left P Q y z)
  omega

#print axioms Fit.tree
#print axioms Fit.join
#print axioms Fit.glue_dist
end KiwiLean.R412.Stretch.Cone
