import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith

/-! The disconnected padding of Camia--Conijn--Kiss, equation (28),
is separated even from the actual finite lattice clouds. A finite cloud
is not a connected subset of the plane: its vertices are joined by
chains of microscopic length, which is enough. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Metric Set Relation TopologicalSpace
variable {E:Type*} [MetricSpace E]

def twoPoint (u v:E):NonemptyCompacts E:=
  ⟨⟨{u,v},((finite_singleton v).insert u).isCompact⟩,⟨u,by simp⟩⟩

def smallChains (C:Set E)(h:ℝ):Prop:=∀x∈C,∀y∈C,
  ReflTransGen (fun a b=>b∈C ∧ dist a b≤h) x y

private theorem close_to_two (C:NonemptyCompacts E)(u v:E){r:ℝ}
    (close:dist C (twoPoint u v)<r):
    (C:Set E)⊆ball u r∪ball v r ∧ ((C:Set E)∩ball u r).Nonempty ∧
      ((C:Set E)∩ball v r).Nonempty:=by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at close
  have fin:=hausdorffEDist_ne_top_of_nonempty_of_bounded C.nonempty (twoPoint u v).nonempty
    C.isCompact.isBounded (twoPoint u v).isCompact.isBounded
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,lt⟩:=exists_dist_lt_of_hausdorffDist_lt hx close fin
    change y∈({u,v}:Set E) at hy
    rcases (show y=u ∨ y=v by simpa only [mem_insert_iff,mem_singleton_iff] using hy) with rfl|rfl
    · exact .inl lt
    · exact .inr lt
  · obtain ⟨x,xc,g⟩:=exists_dist_lt_of_hausdorffDist_lt' (y:=u)
        (show u∈twoPoint u v by change u∈({u,v}:Set E);simp) close fin
    exact ⟨x,xc,g⟩
  obtain ⟨x,xc,g⟩:=exists_dist_lt_of_hausdorffDist_lt' (y:=v)
      (show v∈twoPoint u v by change v∈({u,v}:Set E);simp) close fin
  exact ⟨x,xc,g⟩

theorem finite_chain_padding_gap (C:NonemptyCompacts E)(u v:E){r h:ℝ}
    (hpos:0≤h)(apart:2*r+h≤dist u v)(walk:smallChains (C:Set E) h):
    r≤dist C (twoPoint u v):=by
  by_contra! close
  obtain ⟨cover,⟨x,xc,xu⟩,y,yc,yv⟩:=close_to_two C u v close
  have chain:=walk x xc y yc
  have through:∀z,ReflTransGen (fun a b=>b∈(C:Set E) ∧ dist a b≤h) x z→dist z u<r:=by
    intro z W
    induction W with
    | refl => exact xu
    | @tail a b _ step ih =>
      rcases cover step.1 with left|right
      · exact left
      apply False.elim
      have tri:dist u v≤dist u a+dist a b+dist b v:=
        (dist_triangle u b v).trans (add_le_add_left (dist_triangle u a b) _)
      rw [dist_comm u a] at tri
      have right':dist b v<r:=right
      linarith [step.2]
  have hu:=through y chain
  have tri:=dist_triangle u y v
  rw [dist_comm u y] at tri
  have hy:dist y v<r:=yv
  linarith

theorem connected_padding_gap (C:NonemptyCompacts E)(u v:E){r:ℝ}
    (apart:2*r≤dist u v)(conn:IsPreconnected (C:Set E)):
    r≤dist C (twoPoint u v):=by
  by_contra! close
  obtain ⟨cover,l,h⟩:=close_to_two C u v close
  obtain ⟨x,_,xu,xv⟩:=conn _ _ isOpen_ball isOpen_ball cover l h
  have a:dist x u<r:=xu
  have b:dist x v<r:=xv
  have tri:=dist_triangle u x v
  rw [dist_comm u x] at tri
  linarith

#print axioms finite_chain_padding_gap
#print axioms connected_padding_gap
end KiwiLean.R404.GPSRoom
end
