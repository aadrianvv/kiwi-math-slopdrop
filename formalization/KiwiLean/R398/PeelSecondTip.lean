import KiwiLean.R398.PeelTipMove

/-!
# Transport of the other endpoint of the white arc

The old white width is L. If the mark survives, use its unique new
coordinate. Otherwise stop at the clockwise end of the contact,
not at an arbitrary point with small angular distance from the tip.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Splice

variable {V : Set Site} {p : Site} {D : Pointed V} {G : Gap D p} (S : Splice G)

def last (L : ℝ) := if L < S.v then S.pull L else G.b
def width (c : Bool) (L : ℝ) := S.last L - G.shift c

theorem last_mem {L : ℝ} (wide : S.u < L) : S.last L ∈ Ioc G.a G.b := by
  unfold last
  split_ifs with early
  · exact Ioo_subset_Ioc_self (S.inside ⟨wide,early⟩)
  · exact ⟨G.ab,le_rfl⟩

theorem width_range (c : Bool) {L : ℝ} (wide : S.u < L) :
    S.width c L ∈ Ioc 0 (2*π) :=
  ⟨sub_pos.mpr ((G.shift_le c).trans_lt (S.last_mem wide).1),
    (sub_le_sub_right (S.last_mem wide).2 _).trans (G.shift_top c)⟩

theorem last_order {L t : ℝ} (wide : S.u < L) (ht : t ∈ Ioo G.a G.b) :
    t < S.last L ↔ G.pos t < L := by
  unfold last
  split_ifs with valid
  · have hl : L ∈ Ioo S.u S.v := ⟨wide,valid⟩
    exact (S.mono.lt_iff_lt ht (S.inside hl)).symm.trans (by rw [S.back hl])
  · exact iff_of_true ht.2 ((S.limits ht).2.trans_le (le_of_not_gt valid))

theorem width_order (c : Bool) {L t : ℝ} (wide : S.u < L) (ht : t ∈ Ioo G.a G.b) :
    t-G.shift c < S.width c L ↔ G.pos t < L := by
  rw [width,sub_lt_sub_iff_right,S.last_order wide ht]

theorem width_carry (c : Bool) {L x : ℝ} (wide : S.u < L) (hx : x ∈ Ioo S.u S.v) :
    S.carry c x < S.width c L ↔ x < L := by
  rw [carry,S.width_order c wide (S.inside hx),S.back hx]

theorem width_edge (c : Bool) (L : ℝ) :
    (G.next c).edge (S.width c L) = G.E.edge (S.last L) := G.new_edge c _

theorem width_image (c : Bool) {L : ℝ} (wide : S.u < L) :
    ((G.next c).edge (S.width c L) = D.edge L ∧ D.edge L ∉ tile p) ∨
      S.v ≤ L ∧ (G.next c).edge (S.width c L) = D.edge S.v := by
  rw [S.width_edge,last]
  split_ifs with early
  · exact Or.inl ⟨S.coincide ⟨wide,early⟩,S.off ⟨wide,early⟩⟩
  · exact Or.inr ⟨le_of_not_gt early,S.at_right.symm⟩

theorem mark_order (c : Bool) {L d : ℝ} (wide : S.u < L) (sep : 1/2 ≤ distEnd d)
    (low : 2*π-L ≤ 1 → d < L) :
    MarkOrder D (G.next c) p (2*π-L) (2*π-S.width c L) (S.carry c d) where
  white h := by linarith only [(S.width_carry c wide (S.central sep)).mpr (low h)]
  left _ t ht hit := by
    have le := G.tile_signed S.mesh S.rp S.sm c ht hit
    have eq := G.signed_sum S.mesh S.rp S.sm c
    rw [width]
    linarith only [le,eq,(S.last_mem wide).2]
  other := by
    have neg (E : Pointed (keep V p)) (w : ℝ) : E.edge (-(2*π-w)) = E.edge w := by
      rw [neg_sub,E.edge_periodic.sub_eq]
    rw [neg,neg_sub,D.edge_periodic.sub_eq]
    rcases S.width_image c wide with h|⟨le,eq⟩
    · exact Or.inl h
    · refine Or.inr ⟨2*π-S.v,by linarith only [le],
        by linarith only [S.old_right,S.small,two_le_pi],?_⟩
      rw [neg_sub,D.edge_periodic.sub_eq]
      exact ⟨by rw [S.at_right];exact G.on_right,eq⟩

end Splice
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
