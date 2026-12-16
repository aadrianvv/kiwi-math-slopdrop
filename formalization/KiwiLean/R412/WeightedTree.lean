import KiwiLean.R412.TreeLeaves

/-!
# R412: the split metric is exactly weighted path distance

Every walk has at least the split cost. A trail attains it: its tail
cannot use the first edge, so both endpoints of the tail have the same
coordinate in that cut. The result uses Mathlib walks on the original
vertex type, and permits arbitrary nonnegative lengths.
-/

set_option autoImplicit false
open SimpleGraph
noncomputable section

namespace KiwiLean.R412.TreeCuts

variable {V : Type*} {G : SimpleGraph V} {x y z : V}

def walkCost (w : G.edgeSet → ℝ) : {x y : V} → G.Walk x y → ℝ
  | _,_,.nil => 0
  | x,_,.cons (v := y) h p => w ⟨s(x,y),(G.mem_edgeSet).mpr h⟩ + walkCost w p

variable (T : SplitTree V G.edgeSet) [Fintype G.edgeSet]
  (hid : ∀ e, s(T.u e,T.v e) = e.val)

include hid in
theorem adj_length (h : G.Adj x y) :
    pdist T.metric x y = T.cost ⟨s(x,y),(G.mem_edgeSet).mpr h⟩ := by
  let e : G.edgeSet := ⟨s(x,y),(G.mem_edgeSet).mpr h⟩
  change _ = T.cost e
  rcases Sym2.eq_iff.mp (hid e : s(T.u e,T.v e) = s(x,y)) with he|he
  · rw [← he.1,← he.2,T.edge_length]
  · rw [← he.2,← he.1,pdist_sym,T.edge_length]

include hid in
theorem walk_lower (p : G.Walk x y) : pdist T.metric x y ≤ walkCost T.cost p := by
  induction p with
  | nil => exact (pdist_zero _ _).le
  | @cons a b c h p ih =>
    rw [walkCost,← adj_length T hid h]
    exact (pdist_tri _ _ _ _).trans (add_le_add le_rfl ih)

variable {o : V} (hcut : T.side = cut G o)

include hid hcut in
theorem path_step (h : G.Adj x y) (p : G.Walk y z) (hp : s(x,y) ∉ p.edges) :
    pdist T.metric x z = T.cost ⟨s(x,y),(G.mem_edgeSet).mpr h⟩ + pdist T.metric y z := by
  let e : G.edgeSet := ⟨s(x,y),(G.mem_edgeSet).mpr h⟩
  have hr : (G.deleteEdges {e.val}).Reachable y z :=
    reachable_deleteEdges_iff_exists_walk.mpr ⟨p,hp⟩
  have hs : T.side e z = T.side e y := by
    rw [hcut]
    exact decide_eq_decide.mpr (not_congr ⟨fun h => h.trans hr.symm,fun h => h.trans hr⟩)
  have hh := T.across e z
  change _ = T.cost e + _
  rcases Sym2.eq_iff.mp (hid e : s(T.u e,T.v e) = s(x,y)) with he|he
  · rw [hs,← he.2,T.finish,ite_eq_left rfl] at hh
    rw [← he.1,← he.2]
    linarith
  · rw [hs,← he.1,T.start] at hh
    simp only [Bool.false_eq_true,ite_false] at hh
    rw [← he.2,← he.1]
    linarith

include hid hcut in
theorem trail_exact (p : G.Walk x y) (hp : p.IsTrail) :
    pdist T.metric x y = walkCost T.cost p := by
  induction p with
  | nil => exact pdist_zero _ _
  | @cons a b c h p ih =>
    obtain ⟨hp,he⟩ := (Walk.isTrail_cons h p).mp hp
    rw [walkCost,path_step T hid hcut h p he,ih hp]

variable [Fintype V] [G.LocallyFinite]

/-- Every rooted finite weighted simple tree gives the exact star model,
with all the degree-one leaves, the original edge set, and genuine
weighted shortest-path distances. -/
theorem weighted_tree (hG : G.IsTree) (o : V) (w : G.edgeSet → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ T : SplitTree V G.edgeSet, T.cost = w ∧ T.side = cut G o ∧
      (∀ e, T.side e o = false) ∧ (∀ e, s(T.u e,T.v e) = e.val) ∧
      T.spans (fun x : {x : V // G.degree x = 1} => x.val) ∧
      ∀ (x y : V), (∀ p : G.Walk x y, pdist T.metric x y ≤ walkCost w p) ∧
        ∀ p : G.Walk x y, p.IsTrail → pdist T.metric x y = walkCost w p := by
  obtain ⟨T,hw',hs,hroot,hid⟩ := exists_tree hG o w hw
  subst w
  exact ⟨T,rfl,hs,hroot,hid,degree_one_spans T hid,fun _ _ =>
    ⟨walk_lower T hid,trail_exact T hid hs⟩⟩

end KiwiLean.R412.TreeCuts
