import KiwiLean.R398.PeelSecondTip

/-!
# Genuine hexagonal vertices for the tip and for all marks

A vertex meets at least three distinct closed cells of the full
tiling. In particular it cannot be a crossing-edge midpoint. This
condition refers to physical points, not to an angular discretization.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def Corner (z : ℂ) : Prop := ∀ x y : Site, ∃ q, q ≠ x ∧ q ≠ y ∧ z ∈ tile q

namespace Corner

variable {V : Set Site} {z : ℂ} {x y q : Site}

theorem triple (xy : x ≠ y) (qx : q ≠ x) (qy : q ≠ y)
    (hx : z ∈ tile x) (hy : z ∈ tile y) (hq : z ∈ tile q) : Corner z := by
  intro u v
  by_cases a : x = u ∨ x = v
  · by_cases b : y = u ∨ y = v
    · exact ⟨q,by grind,by grind,hq⟩
    · exact ⟨y,not_or.mp b |>.1,not_or.mp b |>.2,hy⟩
  · exact ⟨x,not_or.mp a |>.1,not_or.mp a |>.2,hx⟩

theorem not_middle (h : Corner z) (e : adjacent x y) : z ≠ middle x y := by
  obtain ⟨q,a,b,hq⟩ := h x y
  rintro rfl
  exact (middle_only e hq).elim a b

theorem of_limit (a : x ∈ V) (b : y ∉ V) (hx : z ∈ tile x) (hy : z ∈ tile y)
    (lim : z ∈ closure (frontier (tileRegion V) \ (tile x ∩ tile y))) : Corner z := by
  have included : frontier (tileRegion V) \ (tile x ∩ tile y) ⊆
      unionTiles {r | r ≠ x ∧ r ≠ y} := by
    rintro w ⟨hw,off⟩
    rw [frontier_tiles] at hw
    obtain ⟨s,hs,sw⟩ := mem_union.mp hw.1
    obtain ⟨t,ht,tw⟩ := mem_union.mp hw.2
    rcases eq_or_ne s x with rfl|ne
    · refine mem_union.mpr ⟨t,⟨fun eq => ht (eq.symm ▸ a),?_⟩,tw⟩
      intro eq
      exact off ⟨sw,eq ▸ tw⟩
    · exact mem_union.mpr ⟨s,⟨ne,fun eq => b (eq ▸ hs)⟩,sw⟩
  obtain ⟨r,⟨rx,ry⟩,hit⟩ := mem_union.mp (closure_minimal included (closed_all _) lim)
  exact triple (x := x) (y := y) (q := r) (fun eq => b (eq ▸ a)) rx ry hx hy hit

theorem contact_end {p : Site} (border : z ∈ frontier (tileRegion (keep V p)))
    (hit : z ∈ tile p)
    (lim : z ∈ closure (frontier (tileRegion (keep V p)) \ tile p)) : Corner z := by
  rw [frontier_tiles] at border
  obtain ⟨s,hs,sw⟩ := mem_union.mp border.1
  refine of_limit hs (fun inK => (keep_mem inK).2 rfl) sw hit (closure_mono ?_ lim)
  exact fun _ h => ⟨h.1,fun both => h.2 both.2⟩

end Corner

theorem edge_sub {V : Set Site} {x y : Site} (hx : x ∈ V) (hy : y ∉ V) :
    tile x ∩ tile y ⊆ frontier (tileRegion V) := by
  rw [frontier_tiles]
  exact fun _ h => ⟨mem_union.mpr ⟨x,hx,h.1⟩,mem_union.mpr ⟨y,hy,h.2⟩⟩

theorem edge_proper {V : Set Site} (dom : Domain V) {y : Site} (hy : y ∉ V) :
    ∃ z ∈ frontier (tileRegion V), z ∉ tile y := by
  classical
  obtain ⟨x,hx,maximal⟩ := Finset.exists_max_image dom.1.toFinset
    (fun s => |s.1-y.1|) ⟨0,dom.1.mem_toFinset.mpr dom.2.1⟩
  have h := dom.1.mem_toFinset.mp hx
  obtain ⟨q,e,gt⟩ := farther y x
  have hq : q ∉ V := fun inV => gt.not_ge (maximal q (dom.1.mem_toFinset.mpr inV))
  refine ⟨middle x q,edge_frontier h hq e,?_⟩
  intro hit
  rcases middle_only e hit with eq|eq
  · exact hy (eq.symm ▸ h)
  · rw [← eq,sub_self,abs_zero] at gt
    exact gt.not_ge (abs_nonneg _)

namespace Pointed

variable {V : Set Site} (D : Pointed V)

include D in
theorem corner_on_edge (dom : Domain V) {x y : Site}
    (hx : x ∈ V) (hy : y ∉ V) (e : adjacent x y) :
    ∃ z ∈ tile x ∩ tile y, Corner z := by
  have mid : middle x y ∈ tile x ∩ tile y :=
    ⟨middle_tile e,by rw [middle_swap];exact middle_tile (adjacent_symm e)⟩
  have diff : transverse x y ≠ middle x y :=
    dist_ne_zero.mp (ne_of_eq_of_ne (transverse_dist e) (by norm_num))
  obtain ⟨z,hz,off⟩ := edge_proper dom hy
  obtain ⟨s,t,st,short,eq⟩ := D.full_arc (edge_sub hx hy) ((tile_compact x).inter_right (tile_closed y))
    ((tile_convex x).inter (tile_convex y)).isPreconnected ⟨_,transverse_mem e,_,mid,diff⟩
    ⟨z,hz,fun h => off h.2⟩
  obtain ⟨a,b,_,_,ab,ba,gap⟩ := D.gap st short eq
  have mem : D.edge a ∈ tile x ∩ tile y := by
    by_contra outside
    exact lt_irrefl _ (((gap a ⟨le_rfl,le_add_of_nonneg_right two_pi_pos.le⟩).mp outside).1)
  refine ⟨_,mem,Corner.of_limit hx hy mem.1 mem.2 ?_⟩
  have map : MapsTo D.edge (Ioo a b) (frontier (tileRegion V) \ (tile x ∩ tile y)) := by
    intro w hw
    exact ⟨D.edge_mem w,(gap w ⟨hw.1.le,hw.2.le.trans ba.le⟩).mpr hw⟩
  have full := map.closure D.edge_cont
  rw [closure_Ioo ab.ne] at full
  exact full (left_mem_Icc.mpr ab.le)

theorem corner_near (dom : Domain V) (t : ℝ) :
    ∃ s ∈ Ioc 0 (2*π), Corner (D.edge s) ∧ ∃ x ∈ V, D.edge s ∈ tile x ∧ D.edge t ∈ tile x := by
  have hit := D.edge_mem t
  rw [frontier_tiles] at hit
  obtain ⟨x,hx,xt⟩ := mem_union.mp hit.1
  obtain ⟨y,hy,yt⟩ := mem_union.mp hit.2
  obtain ⟨z,⟨xz,yz⟩,corner⟩ := D.corner_on_edge dom hx hy
    ((touching xt yt).resolve_left (fun eq => hy (eq ▸ hx)))
  have hz : z ∈ frontier (tileRegion V) := by
    exact edge_sub hx hy ⟨xz,yz⟩
  refine ⟨D.offset z,⟨D.offset_pos _,D.offset_le _⟩,?_⟩
  rw [D.edge_offset hz]
  exact ⟨corner,x,hx,xz,xt⟩

end Pointed

namespace Gap

variable {V : Set Site} {p : Site} {D : Pointed V} (G : Gap D p)

theorem corner (c : Bool) : Corner ((G.next c).edge 0) := by
  have free : MapsTo G.E.edge (Ioo G.a G.b) (frontier (tileRegion (keep V p)) \ tile p) :=
    fun t ht => ⟨G.E.edge_mem t,G.free ht⟩
  have full := free.closure G.E.edge_cont
  rw [closure_Ioo G.ab.ne] at full
  rw [next,G.E.repoint_edge,add_zero]
  refine Corner.contact_end (G.E.edge_mem _) (G.pivot_hit c) (full ?_)
  cases c
  · exact left_mem_Icc.mpr G.ab.le
  · exact right_mem_Icc.mpr G.ab.le

end Gap
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
