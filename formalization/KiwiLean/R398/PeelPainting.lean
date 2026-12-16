import KiwiLean.R398.PeelMidTransport

/-!
# The boundary colors are contiguous after an actual reveal

W records outside white neighbors; the counterclockwise white width
is L. A side belongs to the arc exactly when its midpoint does. Both
cuts are genuine vertices, so an endpoint ambiguity is impossible.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

structure Painting {V : Set Site} (D : Pointed V) (W : Set Site) (L : ℝ) : Prop where
  range : L ∈ Ioc 0 (2*π)
  tip : Corner (D.edge 0)
  last : Corner (D.edge L)
  separate : Disjoint V W
  sides : ∀ x y, Exposed V x y → (y ∈ W ↔ D.offset (middle x y) < L)

namespace Painting

variable {V W : Set Site} {p : Site} {D : Pointed V} {L : ℝ} (P : Painting D W L)

theorem initial {V : Set Site} (D : Pointed V) (tip : Corner (D.edge 0)) :
    Painting D Vᶜ (2*π) := by
  refine ⟨⟨two_pi_pos,le_rfl⟩,tip,?_,disjoint_compl_right,fun x y e => ?_⟩
  · rw [show 2*π = 0+2*π by ring,D.edge_periodic]
    exact tip
  · exact iff_of_true e.outside (D.offset_lt e.mem (tip.not_middle e.adj).symm)

include P

theorem arc : D.WhiteArc W (2*π-L) := by
  intro x hx y hy adj
  have e : Exposed V x y :=
    ⟨hx,fun h => Set.disjoint_left.mp P.separate h hy,adj⟩
  refine ⟨D.offset (middle x y),⟨(D.offset_pos _).le,?_⟩,(D.edge_offset e.mem).symm⟩
  rw [sub_sub_cancel]
  exact ((P.sides x y e).mp hy).le

theorem legal (S : Side D) (before : D.offset (middle S.x S.y) < L) :
    available V W S.x :=
  ⟨S.inside,S.y,(P.sides _ _ ⟨S.inside,S.outside,S.adj⟩).mpr before,adjacent_symm S.adj⟩

theorem update {G : Gap D p} (S : Splice G) (wide : S.u < L) (c : Bool) :
    Painting (G.next c) (advance W p c) (S.width c L) := by
  refine ⟨S.width_range c wide,G.corner c,?_,?_,?_⟩
  · rcases S.width_image c wide with ⟨eq,_⟩|⟨_,eq⟩
    · rw [eq];exact P.last
    · rw [eq,S.at_right]
      have h := G.corner true
      rw [Gap.next,G.E.repoint_edge,add_zero] at h
      exact h
  · refine Set.disjoint_left.mpr ?_
    rintro x hx (hw|⟨eq,_⟩)
    · exact Set.disjoint_left.mp P.separate (kept_sub hx) hw
    · exact (keep_mem hx).2 eq
  · intro x y e
    rcases e.split with old|eq
    · have off : y ≠ p := fun eq => old.outside (eq.symm ▸ G.member)
      obtain ⟨mem,same⟩ := S.mid_carry old e.inside c
      rw [same,S.width_carry c wide mem,← P.sides _ _ old]
      exact ⟨fun h => h.elim id (fun both => False.elim (off both.1)),Or.inl⟩
    · subst y
      rw [S.new_before c e wide]
      exact ⟨fun h => h.elim (fun hw => False.elim (Set.disjoint_left.mp P.separate G.member hw))
        (fun both => both.2),fun hc => Or.inr ⟨rfl,hc⟩⟩

end Painting
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
