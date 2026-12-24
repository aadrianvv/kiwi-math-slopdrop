import KiwiLean.R404.TriangularShortcutVoronoiNeighbor
import KiwiLean.R404.ShortcutFixedQuad

/-! R404 SHORTCUTS §5: reverse the literal open-tile crossing
interpretation. Connected compact curves cannot jump between
different open lattice components, including at a Voronoi vertex. -/

noncomputable section

open Set Metric SimpleGraph

namespace KiwiLean.R404.Triangular

theorem finite_equilateralVoronoiTiles_meeting {R : ℝ} (hR : 0 < R)
    {K : Set PhysicalPlane} (hK : IsCompact K) :
    {x : Site | (K ∩ equilateralVoronoiTile R x).Nonempty}.Finite := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  refine (finite_locatedDisk hR 0 (B+(2/3 : ℝ)*R⁻¹)).subset ?_
  rintro x ⟨u,hu,hx⟩
  have H := dist_triangle (scaledEquilateral R x) u (0 : PhysicalPlane)
  rw [dist_zero_right u,dist_comm (scaledEquilateral R x) u] at H
  change dist (scaledEquilateral R x) 0 ≤ B+(2/3 : ℝ)*R⁻¹
  have HB : ‖u‖ ≤ B := hB u hu
  linarith only [H,HB,dist_to_equilateralVoronoi_center_le hR hx]

theorem walk_of_compact_preconnected_openEquilateralTiles
    {R : ℝ} (hR : 0 < R) {ω : Config} {K : Set PhysicalPlane}
    (hK : IsCompact K) (hConst : IsPreconnected K) (hCover : K ⊆ openEquilateralTiles R ω)
    {x y : Site} (hx : x ∈ openSites ω) (hy : y ∈ openSites ω)
    (hxK : (K ∩ equilateralVoronoiTile R x).Nonempty)
    (hyK : (K ∩ equilateralVoronoiTile R y).Nonempty) :
    Walk (openSites ω) x y := by
  classical
  by_contra hn
  let L : Set Site := {z | (K ∩ equilateralVoronoiTile R z).Nonempty}
  have hFin : L.Finite := finite_equilateralVoronoiTiles_meeting hR hK
  let A : Set Site := {z ∈ L | Walk (openSites ω) x z}
  let B : Set Site := {z ∈ L | z ∈ openSites ω ∧ ¬Walk (openSites ω) x z}
  let V₁ := ⋃ z ∈ A, equilateralVoronoiTile R z
  let V₂ := ⋃ z ∈ B, equilateralVoronoiTile R z
  have hV₁ : IsClosed V₁ := (hFin.subset (show A ⊆ L from fun _ h => h.1)).isClosed_biUnion
    (fun z _ => isClosed_equilateralVoronoiTile R z)
  have hV₂ : IsClosed V₂ := (hFin.subset (show B ⊆ L from fun _ h => h.1)).isClosed_biUnion
    (fun z _ => isClosed_equilateralVoronoiTile R z)
  have hSub : K ⊆ V₁ ∪ V₂ := by
    intro u hu
    obtain ⟨z,hz,huz⟩ := mem_iUnion₂.mp (hCover hu)
    have hL : z ∈ L := ⟨u,hu,huz⟩
    by_cases hz' : Walk (openSites ω) x z
    · exact Or.inl (mem_iUnion₂.mpr ⟨z,⟨hL,hz'⟩,huz⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨z,⟨hL,hz,hz'⟩,huz⟩)
  have hN₁ : (K ∩ V₁).Nonempty := by
    obtain ⟨u,hu,hux⟩ := hxK
    exact ⟨u,hu,mem_iUnion₂.mpr ⟨x,⟨⟨u,hu,hux⟩,Walk.refl hx⟩,hux⟩⟩
  have hN₂ : (K ∩ V₂).Nonempty := by
    obtain ⟨u,hu,huy⟩ := hyK
    exact ⟨u,hu,mem_iUnion₂.mpr ⟨y,⟨⟨u,hu,huy⟩,hy,hn⟩,huy⟩⟩
  obtain ⟨u,_,hu₁,hu₂⟩ := isPreconnected_closed_iff.1 hConst _ _ hV₁ hV₂ hSub hN₁ hN₂
  obtain ⟨i,hi,hui⟩ := mem_iUnion₂.mp hu₁
  obtain ⟨j,hj,huj⟩ := mem_iUnion₂.mp hu₂
  have hi' : Walk (openSites ω) x i := hi.2
  have hj' : ¬Walk (openSites ω) x j := hj.2.2
  have hDiff : i ≠ j := by
    rintro rfl
    exact hj' hi'
  exact hj' (hi'.tail (adjacent_of_equilateralVoronoiTiles_intersection hR hDiff hui huj) hj.2.1)

/-- The reverse direction under quantitative endpoint margins. The two
target sets are literal regions for the lattice site centers. -/
theorem ShortcutQuad.crossedBy_openEquilateralTiles_yields_walk
    {Q : ShortcutQuad PhysicalPlane} {R : ℝ} (hR : 0 < R) {ω : Config}
    (hCross : Q.crossedBy (openEquilateralTiles R ω)) {A B : Set PhysicalPlane}
    (hA : ∀ u ∈ Q.firstSide, closedBall u ((2/3 : ℝ)*R⁻¹) ⊆ A)
    (hB : ∀ u ∈ Q.lastSide, closedBall u ((2/3 : ℝ)*R⁻¹) ⊆ B) :
    ∃ x y : Site, scaledEquilateral R x ∈ A ∧ scaledEquilateral R y ∈ B ∧ Walk (openSites ω) x y := by
  obtain ⟨f,s,t,hf,hCrossOn,hF⟩ := hCross
  obtain ⟨hst,hs,ht,_⟩ := hCrossOn
  let K := f '' Icc s t
  have hK : IsCompact K := isClosed_Icc.isCompact.image hf
  have hConst : IsPreconnected K := (isConnected_shortcutTime_Icc hst.le).isPreconnected.image f hf.continuousOn
  obtain ⟨x,hx,hxs⟩ := mem_iUnion₂.mp (hF s ⟨le_rfl,hst.le⟩)
  obtain ⟨y,hy,hyt⟩ := mem_iUnion₂.mp (hF t ⟨hst.le,le_rfl⟩)
  refine ⟨x,y,hA (f s) hs ?_,hB (f t) ht ?_,?_⟩
  · rw [mem_closedBall,dist_comm]
    exact dist_to_equilateralVoronoi_center_le hR hxs
  · rw [mem_closedBall,dist_comm]
    exact dist_to_equilateralVoronoi_center_le hR hyt
  · refine walk_of_compact_preconnected_openEquilateralTiles hR hK hConst ?_ hx hy ?_ ?_
    · rintro z ⟨u,hu,rfl⟩
      exact hF u hu
    · exact ⟨f s,mem_image_of_mem f ⟨le_rfl,hst.le⟩,hxs⟩
    · exact ⟨f t,mem_image_of_mem f ⟨hst.le,le_rfl⟩,hyt⟩

#print axioms walk_of_compact_preconnected_openEquilateralTiles
#print axioms ShortcutQuad.crossedBy_openEquilateralTiles_yields_walk

end KiwiLean.R404.Triangular
