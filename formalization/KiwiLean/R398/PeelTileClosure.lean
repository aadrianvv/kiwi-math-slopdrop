import KiwiLean.R398.PeelConvex

/-!
# Closed cells, interior cells and the actual frontier

The entire family is locally finite. A tile centered outside a
site set misses its open region, including at a corner: approach the
corner from within that tile along a spoke of strict nearest points.
Thus the frontier consists precisely of contacts between an inside
and an outside tile.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real
open scoped Topology
noncomputable section

theorem locally_finite_tiles : LocallyFinite tile := by
  intro z
  refine ⟨ball z 1,ball_mem_nhds z zero_lt_one,(finite_euclideanDisk (‖z‖+2)).subset ?_⟩
  rintro s ⟨w,hit,close⟩
  change euclideanRadius s < _
  have near := (dist_triangle z w (center s)).trans_lt
    (add_lt_add_of_lt_of_le (by rw [dist_comm];exact mem_ball.mp close) (tile_bound hit))
  rw [← center_norm]
  have tr := dist_triangle (center s) z 0
  rw [dist_zero_right,dist_zero_right,dist_comm (center s) z] at tr
  linarith only [tr,near]

theorem closed_all (V : Set Site) : IsClosed (unionTiles V) := by
  have lf : LocallyFinite (fun s : V => tile s) :=
    locally_finite_tiles.comp_injective Subtype.val_injective
  simpa only [unionTiles,iUnion_subtype] using lf.isClosed_iUnion (fun s => tile_closed _)

theorem tile_subset_closure {V : Set Site} {s : Site} (hs : s ∈ V) :
    tile s ⊆ closure (tileRegion V) := by
  intro z hz
  simpa only [spoke_one] using spoke_closed hs hz (right_mem_Icc.mpr zero_le_one)

theorem closure_tiles (V : Set Site) : closure (tileRegion V) = unionTiles V := by
  refine Subset.antisymm (closure_minimal interior_subset (closed_all V)) ?_
  intro z hz
  obtain ⟨s,hs,hit⟩ := mem_union.mp hz
  exact tile_subset_closure hs hit

theorem spoke_strict {s q : Site} {z : ℂ} (hit : z ∈ tile s) (ne : s ≠ q)
    {t : ℝ} (ht : t ∈ Ico 0 1) :
    dist (spoke s z t) (center s) < dist (spoke s z t) (center q) := by
  have eq : spoke s z t = (1-t) • center s + t • z := by
    rw [spoke,Complex.real_smul,Complex.real_smul];push_cast;ring
  have pos := zero_lt_one.trans_le (separated ne)
  have old := pow_le_pow_left₀ dist_nonneg (hit q) 2
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg,← sub_neg,eq,affine_distances _ _ _ _ _ _ (by ring),
    dist_self]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ht.2)
    (by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub,neg_lt_zero] using sq_pos_of_pos pos))
    (mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr old))

theorem tile_outside {V : Set Site} {s : Site} (hs : s ∉ V) :
    tile s ⊆ (tileRegion V)ᶜ := by
  intro z hz
  have off : MapsTo (spoke s z) (Ico 0 1) (tileRegion V)ᶜ := by
    intro t ht inside
    obtain ⟨q,hq,hit⟩ := mem_union.mp (show spoke s z t ∈ unionTiles V from interior_subset inside)
    exact (spoke_strict hz (fun eq => hs (eq ▸ hq)) ht).not_ge (hit s)
  have lim := off.closure (by unfold spoke;fun_prop)
  rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1),(show IsOpen (tileRegion V) from isOpen_interior).isClosed_compl.closure_eq] at lim
  simpa only [spoke_one] using lim (right_mem_Icc.mpr zero_le_one)

theorem outside_tiles (V : Set Site) : (tileRegion V)ᶜ = unionTiles Vᶜ := by
  apply Subset.antisymm
  · have sub : (unionTiles Vᶜ)ᶜ ⊆ unionTiles V := by
      intro z out
      obtain ⟨s,h⟩ := tile_near z
      by_cases m : s ∈ V
      · exact mem_union.mpr ⟨s,m,h⟩
      · exact False.elim (out (mem_union.mpr ⟨s,m,h⟩))
    exact compl_subset_comm.mp (interior_maximal sub (closed_all _).isOpen_compl)
  · intro z hz
    obtain ⟨s,hs,hit⟩ := mem_union.mp hz
    exact tile_outside hs hit

theorem frontier_tiles (V : Set Site) : frontier (tileRegion V) = unionTiles V ∩ unionTiles Vᶜ := by
  rw [frontier,closure_tiles,(show IsOpen (tileRegion V) from isOpen_interior).interior_eq,sdiff_eq,outside_tiles]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
