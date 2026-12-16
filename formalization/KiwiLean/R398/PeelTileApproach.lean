import KiwiLean.R398.PeelTileNeighborhood

/-!
# Connected interior approach regions, including reentrant corners

Within a closed tile the open physical domain is convex: every
outside center is strictly farther away. At a shared vertex of two
inside tiles, approach it along their common edge. This gives points
inside both closed tiles and the open domain in every small ball.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace TileDomain

theorem nearer {V : Set Site} {z : ℂ} {s : Site} (hit : z ∈ tile s) (inside : z ∈ tileRegion V)
    {t : Site} (out : t ∉ V) : dist z (center s) < dist z (center t) := by
  by_contra! h
  have tz : z ∈ tile t := fun q => h.trans (hit q)
  exact tile_outside out tz inside

theorem sufficient {V : Set Site} {z : ℂ} {s : Site}
    (cmp : ∀ t ∉ V, dist z (center s) < dist z (center t)) : z ∈ tileRegion V := by
  by_contra out
  have hit : z ∈ unionTiles Vᶜ := by rwa [← outside_tiles]
  obtain ⟨t,ht,zt⟩ := mem_union.mp hit
  exact (cmp t ht).not_ge (zt s)

theorem interpolate {V : Set Site} {s : Site} {z w : ℂ}
    (zs : z ∈ tile s) (ws : w ∈ tile s) (inside : w ∈ tileRegion V)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (sum : a+b=1) :
    a • z + b • w ∈ tileRegion V := by
  apply sufficient (s := s)
  intro t out
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg,← sub_neg,affine_distances _ _ _ _ _ _ sum]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha
    (sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg (zs t) 2))) (mul_neg_of_pos_of_neg hb
    (sub_neg.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr (nearer ws inside out))))

theorem open_part_convex (V : Set Site) (s : Site) : Convex ℝ (tile s ∩ tileRegion V) := by
  rintro z ⟨zs,iz⟩ w ⟨ws,iw⟩ a b ha hb sum
  refine ⟨tile_convex _ zs ws ha hb sum,?_⟩
  rcases hb.eq_or_lt with eq|lt
  · rw [← eq,show a = 1 by linarith only [sum,eq],zero_smul,add_zero,one_smul];exact iz
  · exact interpolate zs ws iw ha lt sum

theorem nearby_overlap {V : Set Site} {s t : Site} {z : ℂ} (zs : z ∈ tile s) (zt : z ∈ tile t)
    (hs : s ∈ V) (ht : t ∈ V) {r : ℝ} (rp : 0 < r) :
    ∃ w ∈ tileRegion V ∩ ball z r, w ∈ tile s ∧ w ∈ tile t := by
  obtain ⟨m,mi,ms,mt⟩ : ∃ m ∈ tileRegion V, m ∈ tile s ∧ m ∈ tile t := by
    rcases touching zs zt with rfl|e
    · exact ⟨center s,Banks.center_in hs,center_tile s,center_tile s⟩
    exact ⟨middle s t,Crosscut.middle_inside hs ht e,middle_tile e,
      by rw [middle_swap];exact middle_tile (adjacent_symm e)⟩
  let f : ℝ → ℂ := fun b => (1-b) • z + b • m
  have fc : Continuous f := by unfold f;fun_prop
  have pre : f ⁻¹' ball z r ∈ 𝓝 (0:ℝ) :=
    (isOpen_ball.preimage fc).mem_nhds (by simpa [f] using mem_ball_self (x := z) rp)
  obtain ⟨δ,dp,inside⟩ := Metric.mem_nhds_iff.mp pre
  obtain ⟨b,bp,small⟩ := exists_between (lt_min dp zero_lt_one)
  have le := sub_nonneg.mpr (lt_min_iff.mp small).2.le
  have nz : b ∈ ball (0:ℝ) δ := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos bp]
    exact (lt_min_iff.mp small).1
  exact ⟨f b,⟨interpolate zs ms mi le bp (by ring),inside nz⟩,
    tile_convex _ zs ms le bp.le (by ring),tile_convex _ zt mt le bp.le (by ring)⟩

theorem approach_preconnected (V : Set Site) {z : ℂ} {r : ℝ}
    (rp : 0 < r) (near : centered z r) : IsPreconnected (tileRegion V ∩ ball z r) := by
  apply isPreconnected_of_forall_pair
  rintro x ⟨xi,xr⟩ y ⟨yi,yr⟩
  obtain ⟨s,hs,xs⟩ := mem_union.mp (interior_subset xi)
  obtain ⟨t,ht,yt⟩ := mem_union.mp (interior_subset yi)
  obtain ⟨w,⟨wi,wr⟩,ws,wt⟩ := nearby_overlap (near _ xr _ xs) (near _ yr _ yt) hs ht rp
  let A := fun q => (tile q ∩ tileRegion V) ∩ ball z r
  have sub (q) : A q ⊆ tileRegion V ∩ ball z r := fun _ h => ⟨h.1.2,h.2⟩
  have pre (q) : IsPreconnected (A q) :=
    ((open_part_convex V q).inter (convex_ball z r)).isPreconnected
  exact ⟨A s ∪ A t,union_subset (sub _) (sub _),Or.inl ⟨⟨xs,xi⟩,xr⟩,Or.inr ⟨⟨yt,yi⟩,yr⟩,
    IsPreconnected.union w ⟨⟨ws,wi⟩,wr⟩ ⟨⟨wt,wi⟩,wr⟩ (pre _) (pre _)⟩

theorem approach (V : Set Site) (z : ℂ) (s : Set ℂ) (hs : s ∈ 𝓝 z) :
    ∃ t ∈ 𝓝 z, t ⊆ s ∧ IsPreconnected (tileRegion V ∩ t) := by
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r,rp,le,near⟩ := centered_ball z ep
  exact ⟨ball z r,ball_mem_nhds _ rp,(ball_subset_ball le).trans sub,approach_preconnected V rp near⟩

end TileDomain
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
