import KiwiLean.R398.PeelTileApproach

/-!
# The lattice no-holes condition is the planar no-holes condition

Any point of the physical complement belongs to a closed outside
tile. Join it to that center, then draw the lattice escape walk in
the outside region. This makes its actual complementary component
unbounded, even if the original point is a boundary vertex.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace TileDomain

open Bornology

theorem origin {V : Set Site} (dom : Domain V) : (0:ℂ) ∈ tileRegion V := by
  have inside := Banks.center_in dom.2.1
  have zero : center 0 = 0 := by
    rw [← norm_eq_zero,center_norm]
    simp [euclideanRadius,equilateral]
  rwa [zero] at inside

theorem bounded {V : Set Site} (dom : Domain V) : IsBounded (tileRegion V) :=
  (dom.1.isCompact_biUnion (fun s _ => tile_compact s)).isBounded.subset interior_subset

theorem pathConnected {V : Set Site} (dom : Domain V) : IsPathConnected (tileRegion V) := by
  refine ⟨center 0,Banks.center_in dom.2.1,?_⟩
  intro z hz
  obtain ⟨s,hs,sz⟩ := mem_union.mp (interior_subset hz)
  exact (Banks.join_walk (dom.2.2.1 _ hs)).trans (Banks.join_spoke hs sz Subset.rfl hz)

theorem escape {V : Set Site} (dom : Domain V) {z : ℂ} (out : z ∉ tileRegion V) (R : ℝ) :
    ∃ w ∈ connectedComponentIn (tileRegion V)ᶜ z, R < ‖w‖ := by
  have miss : z ∈ unionTiles Vᶜ := by rwa [← outside_tiles]
  obtain ⟨s,hs,sz⟩ := mem_union.mp miss
  obtain ⟨t,walk,far⟩ := dom.2.2.2 _ hs R
  have sub : unionTiles Vᶜ ⊆ (tileRegion V)ᶜ := (outside_tiles V).symm.subset
  have start : JoinedIn (tileRegion V)ᶜ (center s) z :=
    Banks.join_spoke hs sz (interior_subset.trans sub) out
  have full := start.symm.trans ((Banks.join_walk walk).mono (interior_subset.trans sub))
  have mem : range full.somePath ⊆ (tileRegion V)ᶜ := range_subset_iff.mpr full.somePath_mem
  have conn := isPreconnected_range full.somePath.continuous
  exact ⟨center t,conn.subset_connectedComponentIn ⟨0,full.somePath.source⟩ mem
    ⟨1,full.somePath.target⟩,by rwa [center_norm]⟩

theorem complement_component_unbounded {V : Set Site} (dom : Domain V) {z : ℂ}
    (out : z ∉ tileRegion V) : ¬ IsBounded (connectedComponentIn (tileRegion V)ᶜ z) := by
  intro bd
  obtain ⟨R,le⟩ := bd.exists_norm_le
  obtain ⟨w,hw,lt⟩ := escape dom out R
  exact lt.not_ge (le w hw)

end TileDomain
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
