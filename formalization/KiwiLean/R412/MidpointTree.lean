import KiwiLean.R412.Midpoints

/-!
# R412: bridges survive suppression of the fresh vertices

If an original pair had a detour avoiding its suppressed edge, lift
the detour to the midpoint tree. No step could use that midpoint. The
other half of its length-two replacement then contradicts a tree bridge.
This also covers parallel copies without choosing a canonical copy.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Stretch.Midpoints
open SimpleGraph

variable {X K : Type*} (M : Midpoints X K) {Q : SimpleGraph (X ⊕ K)}

private theorem avoids {x y : X} {k : K} (hQ : Q ≤ M.graph)
    (hne : x ≠ y) (hx : Q.Adj (.inl x) (.inr k)) (hy : Q.Adj (.inl y) (.inr k))
    (u v : X) (huv : ((suppress Q).deleteEdges {s(x,y)}).Adj u v) :
    (Q.deleteEdges {s(Sum.inl x,Sum.inr k)}).Reachable (.inl u) (.inl v) := by
  obtain ⟨⟨hne',j,hu,hv⟩,hd⟩ := deleteEdges_adj.mp huv
  have hn : j ≠ k := by
    intro he
    subst j
    exact hd (Set.mem_singleton_iff.mpr ((M.mid_edge hQ hne' hu hv).trans
      (M.mid_edge hQ hne hx hy).symm))
  have hs (z : X) (h : Q.Adj (.inl z) (.inr j)) :
      (Q.deleteEdges {s(Sum.inl x,Sum.inr k)}).Adj (.inl z) (.inr j) :=
    deleteEdges_adj.mpr ⟨h,by simp [hn]⟩
  exact (hs u hu).reachable.trans (hs v hv).reachable.symm

theorem acyclic (hQ : Q ≤ M.graph) (ht : Q.IsAcyclic) : (suppress Q).IsAcyclic := by
  apply isAcyclic_iff_forall_isBridge.mpr
  rintro ⟨x,y⟩ he
  obtain ⟨hne,k,hx,hy⟩ := ((suppress Q).mem_edgeSet).mp he
  have hb := isAcyclic_iff_forall_isBridge.mp ht ((Q.mem_edgeSet).mpr hx)
  apply isBridge_iff.mpr
  intro hp
  have hxy := lift_reachable Sum.inl (M.avoids hQ hne hx hy) hp
  have hyy : (Q.deleteEdges {s(Sum.inl x,Sum.inr k)}).Adj (.inl y) (.inr k) :=
    deleteEdges_adj.mpr ⟨hy,by simp [Ne.symm hne]⟩
  exact isBridge_iff.mp hb (hxy.trans hyy.reachable)

theorem spanning_tree [Nonempty X] (hQ : Q ≤ M.graph) (ht : Q.IsTree) :
    (suppress Q).IsTree :=
  ⟨M.suppress_connected hQ ht.connected,M.acyclic hQ ht.isAcyclic⟩

/-- Total unweighted stretch of the two links associated to a copy. -/
def stretch (Q : SimpleGraph (X ⊕ K)) (k : K) :=
  Q.dist (.inl (M.left k)) (.inr k) + Q.dist (.inl (M.right k)) (.inr k)

theorem pair_bound (hQ : Q ≤ M.graph) (ht : Q.Connected) (k : K) :
    2*(suppress Q).dist (M.left k) (M.right k) ≤ M.stretch Q k := by
  have hh := ht.dist_triangle (u := .inl (M.left k)) (v := .inr k) (w := .inl (M.right k))
  rw [dist_comm (G := Q) (u := .inr k)] at hh
  exact (M.distance hQ ht _ _).trans hh

end KiwiLean.R412.Stretch.Midpoints
