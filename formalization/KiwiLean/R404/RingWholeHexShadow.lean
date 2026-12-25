import KiwiLean.R398.PeelTileClosure
/-! # The whole-plane touched-tile shadow of any preconnected set is walk-connected

This is the closed hexagon separation argument of R398's `KS.Hex.shadow_walk`,
without carrying a honeycomb probe graph or an auxiliary ambient domain. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set KiwiLean.R404.Triangular

def wholeShadow (K : Set ℂ) := {x : Site | ∃ z ∈ K, z ∈ tile x}
theorem whole_shadow_walk {K : Set ℂ} (connected : IsPreconnected K) {p q : Site}
    (start : p ∈ wholeShadow K) (stop : q ∈ wholeShadow K) : Walk (wholeShadow K) p q := by
  let S := wholeShadow K
  let A := {x | Walk S p x}
  let B := S \ A
  by_contra off
  have cov : K ⊆ unionTiles A ∪ unionTiles B := by
    intro z hz
    obtain ⟨x,hit⟩ := tile_near z
    by_cases mem : x∈A
    · exact Or.inl (mem_union.mpr ⟨x,mem,hit⟩)
    exact Or.inr (mem_union.mpr ⟨x,⟨⟨z,hz,hit⟩,mem⟩,hit⟩)
  obtain ⟨u,hu,up⟩ := start
  obtain ⟨v,hv,vq⟩ := stop
  have meet := isPreconnected_closed_iff.mp connected _ _ (closed_all A) (closed_all B) cov
    ⟨u,hu,mem_union.mpr ⟨p,Walk.refl ⟨u,hu,up⟩,up⟩⟩
    ⟨v,hv,mem_union.mpr ⟨q,⟨⟨v,hv,vq⟩,off⟩,vq⟩⟩
  obtain ⟨z,_,za,zb⟩ := meet
  obtain ⟨i,hi,zi⟩ := mem_union.mp za
  obtain ⟨j,hj,zj⟩ := mem_union.mp zb
  apply hj.2
  rcases touching zi zj with eq|e
  · exact eq ▸ hi
  exact Walk.tail hi e hj.1
#print axioms whole_shadow_walk
end KiwiLean.R398.Arm.Transform.Stop.Peel
