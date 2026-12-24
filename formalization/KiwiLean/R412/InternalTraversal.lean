import KiwiLean.R412.DisplayStep
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# R412: actual traversal of an internal course

Use an augmented-graph path between the two nominal ports.
A path may backtrack, but any change of tag must cross this
particular edge. The displayed coordinate then gives a crossing
with bounded jumps. Interior hits are actual members of the course.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} (N : C.Junctions)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ) {x : X} {e : E}

def Passage (e : E) : Prop :=
  N.onPort e (R.ruler e).left ∧ N.onPort e (R.ruler e).right ∧
  ∃ w : R.graph.Walk (R.ruler e).left (R.ruler e).right,
    ∀ i < w.length, R.atlas.tag (w.getVert i) = R.atlas.tag (w.getVert (i+1)) ∨
      ∃ l, R.atlas.path (w.getVert i) (w.getVert (i+1)) (.single l) ∧ R.plan.long l = e

theorem display_port (h : N.onPort e x) :
    D.display e x = R.amp*T.Bscore e x := by
  obtain ⟨c,v,hv,rfl,f,_,rfl⟩ := h
  obtain ⟨p,hp,h⟩ := D.slice (N.tag c v hv)
  let P := C.panel c
  let Q := P.tree T H
  let u := N.node c v
  have hh : Q.point P.o P.leaf (P.values T H W σ u)
      (Q.onEdge p.val.1 (D.t u)) := ⟨_,_,h⟩
  rw [Choice.display,hp]
  change P.display T H p (D.t u) (P.S.name f) = _
  rw [P.display_eq,Q.vertex_projection P.root P.spans (N.at_node T H W σ hv) hh]
  exact N.location T H W hv f

variable {D N}

theorem Passage.traversal (h : N.Passage e) (a : D.Compatible (N.table D))
    (U : R.Pins) (K : R.Collars)
    (V : Course X) (hm : ∀ x, x ∈ V.order ↔ (N.table D).onEdge e x)
    (hp : ∀ x ∈ V.order, V.pos x = (N.table D).pos e x)
    (hn : ∀ x ∈ V.order, 0 ≤ V.pos x)
    (hb : ∀ x ∈ V.order, V.pos x ≤ (N.table D).length e) : Nonempty (V.Traversal R.U) := by
  obtain ⟨hl,hr,w,hw⟩ := h
  have hs : D.display e (w.getVert 0) = 0 := by
    rw [w.getVert_zero,N.display_port D hl,T.origin,mul_zero]
  have ht : D.display e (w.getVert w.length) = R.amp*T.length e := by
    rw [w.getVert_length,N.display_port D hr]
    rfl
  refine ⟨⟨fun i => D.display e (w.getVert i),w.length,?_,?_,?_,?_⟩⟩
  · intro x hx
    rw [hs]
    exact hn _ hx
  · intro x hx
    rw [ht]
    exact hb _ hx
  · intro i hi
    linarith [(abs_le.mp (D.display_step U K (w.adj_getVert_succ hi) (hw i hi))).1]
  intro i _ _ hi hj
  rw [hs] at hi
  rw [ht] at hj
  have he := D.assigned_of_open (x := w.getVert i) (e := e) ⟨hi,hj⟩
  have hu := a.member (w.getVert i)
  have hv := (a.position (w.getVert i)).trans (D.display_self _).symm
  rw [he] at hu hv
  exact ⟨_,(hm _).mpr hu,(hp _ ((hm _).mpr hu)).trans hv⟩

end KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
