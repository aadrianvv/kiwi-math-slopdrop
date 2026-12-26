import KiwiLean.R404.DriveClearance

/-! A connected physical probe through zero is covered by the
retained component whenever no exterior open path enters its
two-unit neighborhood. Conversely no wired center belongs to the core. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
variable {U : Set Site} {ω : Config}

theorem wired_out {x : Site} (w : x ∈ wired U ω) :
    center x ∉ tileRegion (core U ω) := by
  change center x ∈ (tileRegion (core U ω))ᶜ
  rw [outside_tiles]
  exact mem_union.mpr ⟨x,fun h => (Walk.target_mem h).1 w,center_tile _⟩

theorem protected_probe {K : Set ℂ} (o : IsOpen K) (conn : IsPreconnected K) (z : 0 ∈ K)
    (miss : ∀ x ∈ wired U ω, ∀ w ∈ K, 2 < dist w (center x)) :
    K ⊆ tileRegion (core U ω) := by
  let A := unionTiles (core U ω)
  let B := unionTiles (KiwiLean.R398.Arm.residual U ω \ core U ω)
  have safe {w : ℂ} (m : w ∈ K) {x : Site} (xt : w ∈ tile x) : x ∈ KiwiLean.R398.Arm.residual U ω := by
    have d := tile_bound xt
    refine ⟨fun h => by linarith only [miss x h w m,d],?_⟩
    intro y e h
    linarith only [miss y h w m,d,dist_triangle w (center x) (center y),unit_distance e]
  have covers : K ⊆ A ∪ B := by
    intro w m
    obtain ⟨x,hx⟩ := tile_near w
    by_cases h : x ∈ core U ω
    · exact Or.inl (mem_union.mpr ⟨_,h,hx⟩)
    exact Or.inr (mem_union.mpr ⟨_,⟨safe m hx,h⟩,hx⟩)
  have origin : (0:ℂ) ∈ tile 0 := by
    have eq : center 0 = 0 := by
      rw [← norm_eq_zero,center_norm]
      simp [euclideanRadius,equilateral]
    simpa only [eq] using center_tile 0
  have inside : (K ∩ A).Nonempty :=
    ⟨_,z,mem_union.mpr ⟨0,Walk.refl (safe z origin),origin⟩⟩
  apply interior_maximal _ o
  intro w m
  apply (covers m).resolve_right
  intro out
  obtain ⟨y,_,a,b⟩ := isPreconnected_closed_iff.mp conn A B (closed_all _) (closed_all _)
    covers inside ⟨w,m,out⟩
  obtain ⟨i,hi,iy⟩ := mem_union.mp a
  obtain ⟨j,⟨hj,no⟩,jy⟩ := mem_union.mp b
  rcases touching iy jy with rfl|e
  · exact no hi
  exact no ((show Walk (KiwiLean.R398.Arm.residual U ω) 0 i from hi).tail e hj)

#print axioms protected_probe

end
end KiwiLean.R404.Triangular.Drive
