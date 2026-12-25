import KiwiLean.R398.PeelTileClosure
/-! # A connected continuum in the closed tiles of one color yields a walk of that color
Unlike the uncolored shadow argument, tiles of the opposite spin that touch the
continuum only at a tied corner are NOT eligible as vertices. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set KiwiLean.R404.Triangular
theorem color_walk_of_continuum {W : Set Site} {K : Set ℂ} (h : IsPreconnected K)
    (cover : K⊆unionTiles W) {p q : Site} (pw : p∈W) (qw : q∈W)
    {u v : ℂ} (ku : u∈K) (kv : v∈K) (pu : u∈tile p) (qv : v∈tile q) : Walk W p q := by
  let A := {x | Walk W p x}
  let B := W \ A
  by_contra off
  have cov : K⊆unionTiles A ∪ unionTiles B := by
    intro z hz
    obtain ⟨x,hx,hit⟩ := mem_union.mp (cover hz)
    by_cases mem : x∈A
    · exact Or.inl (mem_union.mpr ⟨x,mem,hit⟩)
    exact Or.inr (mem_union.mpr ⟨x,⟨hx,mem⟩,hit⟩)
  have both := isPreconnected_closed_iff.mp h _ _ (closed_all A) (closed_all B) cov
    ⟨u,ku,mem_union.mpr ⟨p,Walk.refl pw,pu⟩⟩ ⟨v,kv,mem_union.mpr ⟨q,⟨qw,off⟩,qv⟩⟩
  obtain ⟨z,_,za,zb⟩ := both
  obtain ⟨i,hi,zi⟩ := mem_union.mp za
  obtain ⟨j,hj,zj⟩ := mem_union.mp zb
  apply hj.2
  rcases touching zi zj with eq|e
  · exact eq ▸ hi
  exact Walk.tail hi e hj.1
#print axioms color_walk_of_continuum
end KiwiLean.R398.Arm.Transform.Stop.Peel
