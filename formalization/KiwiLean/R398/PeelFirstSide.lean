import KiwiLean.R398.PeelCorners

/-!
# An actual exposed side immediately after the tip

At a physical vertex at least two distinct boundary sides end.
If both their midpoints lay before the tip, one midpoint would be
on the other closed side by connectedness. The midpoint belongs to
exactly its two tiles, so this is impossible.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

structure Side {V : Set Site} (D : Pointed V) where
  x : Site
  y : Site
  inside : x ∈ V
  outside : y ∉ V
  start : D.edge 0 ∈ tile x
  other : D.edge 0 ∈ tile y

namespace Side

variable {V : Set Site} {D : Pointed V} (S : Side D) {r : ℝ}

theorem adj : adjacent S.x S.y :=
  (touching S.start S.other).resolve_left (fun eq => S.outside (eq ▸ S.inside))

theorem mid : middle S.x S.y ∈ tile S.x ∩ tile S.y :=
  ⟨middle_tile S.adj,by rw [middle_swap];exact middle_tile (adjacent_symm S.adj)⟩

theorem border : middle S.x S.y ∈ frontier (tileRegion V) :=
  edge_frontier S.inside S.outside S.adj

theorem pair (tip : Corner (D.edge 0)) :
    ∃ S T : Side D, S.x ≠ T.x ∨ S.y ≠ T.y := by
  have b := D.edge_mem 0
  rw [frontier_tiles] at b
  obtain ⟨x,hx,xt⟩ := mem_union.mp b.1
  obtain ⟨y,hy,yt⟩ := mem_union.mp b.2
  obtain ⟨q,qx,qy,qt⟩ := tip x y
  refine ⟨⟨x,y,hx,hy,xt,yt⟩,?_⟩
  by_cases h : q ∈ V
  · exact ⟨⟨q,y,h,hy,qt,yt⟩,Or.inl qx.symm⟩
  · exact ⟨⟨x,q,hx,h,xt,qt⟩,Or.inr qy.symm⟩

def angle := (D.repoint (-π)).offset (middle S.x S.y)

theorem read : (D.repoint (-π)).edge S.angle = middle S.x S.y :=
  (D.repoint (-π)).edge_offset S.border

theorem original : D.edge (S.angle-π) = middle S.x S.y := by
  simpa only [D.repoint_edge,neg_add_eq_sub] using S.read

theorem near (mesh : D.Mesh r) : |S.angle-π| ≤ 2*r := by
  have range : |S.angle-π| ≤ π := by
    have low : 0 < S.angle := (D.repoint (-π)).offset_pos _
    have high : S.angle ≤ 2*π := (D.repoint (-π)).offset_le _
    rw [abs_le]
    constructor <;> linarith only [low,high]
  have close := mesh _ S.inside _ S.mid.1 _ S.start
  rw [← S.original,D.edge_dist,at_zero] at close
  exact (Boundary.principal range).trans (mul_le_mul_of_nonneg_left close (by norm_num))

theorem before (mesh : D.Mesh r) (small : r ≤ 1/100)
    (T : Side D) (cmp : S.angle ≤ T.angle) (hi : T.angle ≤ π) :
    S.x = T.x ∧ S.y = T.y := by
  let E := D.repoint (-π)
  let K := tile S.x ∩ tile S.y
  have cut : E.edge 0 ∉ K := by
    intro hit
    have close := mesh _ S.inside _ hit.1 _ S.start
    unfold E at close
    rw [D.repoint_edge,add_zero,D.edge_dist,at_zero] at close
    have b := Boundary.principal (show |-π| ≤ π by rw [abs_neg,abs_of_pos pi_pos])
    rw [abs_neg,abs_of_pos pi_pos] at b
    linarith only [b,close,small,two_le_pi]
  have cont := E.offset_cont (edge_sub S.inside S.outside) cut
  have e : E.offset (D.edge 0) = π := by
    have eq : E.edge π = D.edge 0 := by unfold E;rw [D.repoint_edge,neg_add_cancel]
    rw [← eq,E.offset_edge ⟨pi_pos,by linarith only [pi_pos]⟩]
  have mid : S.angle ≤ T.angle := cmp
  have c := ((tile_convex S.x).inter (tile_convex S.y)).isPreconnected
  obtain ⟨z,hz,eq⟩ := c.intermediate_value S.mid ⟨S.start,S.other⟩ cont
    (show T.angle ∈ Icc _ _ from ⟨mid,hi.trans_eq e.symm⟩)
  have read : z = middle T.x T.y := by
    rw [← E.edge_offset (edge_sub S.inside S.outside hz),eq]
    exact T.read
  rw [read] at hz
  exact ⟨(middle_only T.adj hz.1).resolve_right (fun h => T.outside (h ▸ S.inside)),
    (middle_only T.adj hz.2).resolve_left (fun h => S.outside (h.symm ▸ T.inside))⟩

theorem forward (tip : Corner (D.edge 0)) (mesh : D.Mesh r) (small : r ≤ 1/100) :
    ∃ S : Side D, D.offset (middle S.x S.y) ≤ 2*r := by
  obtain ⟨A,B,ne⟩ := pair tip
  have get (S : Side D) (pos : π < S.angle) : D.offset (middle S.x S.y) ≤ 2*r := by
    have bound := (abs_le.mp (S.near mesh)).2
    rw [← S.original,D.offset_edge ⟨sub_pos.mpr pos,by linarith only [bound,small,two_le_pi]⟩]
    exact bound
  rcases lt_or_ge π A.angle with a|a
  · exact ⟨A,get A a⟩
  rcases lt_or_ge π B.angle with b|b
  · exact ⟨B,get B b⟩
  rcases le_total A.angle B.angle with ab|ba
  · obtain ⟨x,y⟩ := A.before mesh small B ab b
    exact False.elim (ne.elim (fun h => h x) (fun h => h y))
  · obtain ⟨x,y⟩ := B.before mesh small A ba a
    exact False.elim (ne.elim (fun h => h x.symm) (fun h => h y.symm))

theorem nonzero (mesh : D.Mesh r) (small : r ≤ 1/100) : (0:Site) ≠ S.x := by
  intro eq
  have hit := S.start
  rw [← eq] at hit
  have close := mesh _ (eq.symm ▸ S.inside) _ hit _ origin_tile
  rw [D.toDiskMap.back_zero,D.edge_project,dist_zero_right,norm_mul,D.unit,Boundary.unit,
    one_mul] at close
  linarith only [close,small]

end Side
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
