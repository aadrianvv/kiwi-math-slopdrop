import KiwiLean.R412.SidePaths
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# R412: actual tree charts in edge-cut coordinates

Delete each edge of a Mathlib simple tree, and orient it away from the
root component. No independent compatibility assumption is needed:
if two such cuts crossed, the fourth corner would have no outgoing edge.
The resulting model has exactly the original edge set and weights.
-/

set_option autoImplicit false
open SimpleGraph
open scoped Classical
noncomputable section

namespace KiwiLean.R412.TreeCuts

variable {V E : Type*}

theorem compatible_of_connected (s : E → V → Bool) (u v : E → V)
    (other : ∀ e f, f ≠ e → s f (u e) = s f (v e))
    (crossing : ∀ (P : V → Prop) x y, P x → ¬P y → ∃ e, P (u e) ≠ P (v e))
    (e f : E) : ∃ i j, ∀ x, s e x = i → s f x ≠ j := by
  by_cases hef : e = f
  · subst f
    exact ⟨true,false,fun _ h => by rw [h]; decide⟩
  let i := !(s e (u f))
  let j := !(s f (u e))
  let P (x : V) := s e x = i ∧ s f x = j
  have hi : s e (u f) ≠ i := by unfold i; cases s e (u f) <;> decide
  have hj : s f (u e) ≠ j := by unfold j; cases s f (u e) <;> decide
  refine ⟨i,j,?_⟩
  intro x hx hy
  obtain ⟨g,hg⟩ := crossing P x (u f) ⟨hx,hy⟩ (fun h => hi h.1)
  apply hg
  by_cases he : g = e
  · subst g
    simp [P,← other e f (Ne.symm hef),hj]
  by_cases hf : g = f
  · subst g
    simp [P,← other f e hef,hi]
  rw [show P (u g) = P (v g) by unfold P; rw [other g e (Ne.symm he),other g f (Ne.symm hf)]]

variable {G : SimpleGraph V}

theorem crossing (hG : G.Connected) (P : V → Prop) (x y : V) (hx : P x) (hy : ¬P y) :
    ∃ a b, G.Adj a b ∧ P a ∧ ¬P b := by
  obtain ⟨p⟩ := hG x y
  induction p with
  | nil => exact False.elim (hy hx)
  | @cons a b c hab _ ih =>
    by_cases h : P b
    · exact ih h hy
    · exact ⟨a,b,hab,hx,h⟩

/-- False on the root component of the deleted graph. -/
def cut (G : SimpleGraph V) (o : V) (e : G.edgeSet) (x : V) :=
  decide (¬(G.deleteEdges {e.val}).Reachable o x)

theorem cut_root (G : SimpleGraph V) (o : V) (e : G.edgeSet) : cut G o e o = false := by
  simp [cut]

theorem cut_other (o : V) {x y : V} (h : G.Adj x y) (f : G.edgeSet) (hf : s(x,y) ≠ f.val) :
    cut G o f x = cut G o f y := by
  have ha : (G.deleteEdges {f.val}).Adj x y := deleteEdges_adj.mpr ⟨h,hf⟩
  exact decide_eq_decide.mpr (not_congr ⟨fun hp => hp.trans ha.reachable,
    fun hp => hp.trans ha.symm.reachable⟩)

/-- Each deleted edge really has endpoints on opposite sides, one of
them reachable from the root after the deletion. -/
theorem exists_oriented (hG : G.IsTree) (o : V) (e : G.edgeSet) :
    ∃ x y, s(x,y) = e.val ∧ cut G o e x = false ∧ cut G o e y = true := by
  have hb := isAcyclic_iff_forall_isBridge.mp hG.isAcyclic e.property
  have hn : ∃ z, ¬ (G.deleteEdges {e.val}).Reachable o z := by
    by_contra! h
    generalize e.val = f at hb h
    cases f with
    | h a b => exact isBridge_iff.mp hb ((h a).symm.trans (h b))
  obtain ⟨z,hz⟩ := hn
  obtain ⟨x,y,hxy,hx,hy⟩ := crossing hG.connected ((G.deleteEdges {e.val}).Reachable o) o z
    (Reachable.refl o) hz
  refine ⟨x,y,?_,by simp [cut,hx],by simp [cut,hy]⟩
  by_contra hh
  have ha : (G.deleteEdges {e.val}).Adj x y := deleteEdges_adj.mpr ⟨hxy,hh⟩
  exact hy (hx.trans ha.reachable)

theorem exists_tree (hG : G.IsTree) (o : V) (w : G.edgeSet → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ T : SplitTree V G.edgeSet, T.cost = w ∧ T.side = cut G o ∧
      (∀ e, T.side e o = false) ∧ ∀ e, s(T.u e,T.v e) = e.val := by
  choose u v huv using exists_oriented hG o
  have other (e f : G.edgeSet) (hne : f ≠ e) : cut G o f (u e) = cut G o f (v e) := by
    have ha : G.Adj (u e) (v e) := (G.mem_edgeSet).mp ((huv e).1.symm ▸ e.property)
    exact cut_other o ha f fun hh => hne (Subtype.ext (hh.symm.trans (huv e).1))
  have conn (P : V → Prop) (x y : V) (hx : P x) (hy : ¬ P y) : ∃ e, P (u e) ≠ P (v e) := by
    obtain ⟨a,b,hab,ha,hb⟩ := crossing hG.connected P x y hx hy
    let e : G.edgeSet := ⟨s(a,b),(G.mem_edgeSet).mpr hab⟩
    refine ⟨e,?_⟩
    rcases Sym2.eq_iff.mp ((huv e).1 : s(u e,v e) = s(a,b)) with h|h <;>
      rw [h.1,h.2] <;> simp [ha,hb]
  exact ⟨⟨cut G o,u,v,w,hw,fun e => (huv e).2.1,fun e => (huv e).2.2,other,
    compatible_of_connected _ _ _ other conn,conn⟩,rfl,rfl,cut_root G o,fun e => (huv e).1⟩

end KiwiLean.R412.TreeCuts
