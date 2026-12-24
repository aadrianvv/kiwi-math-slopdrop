import KiwiLean.R398.KSHexRoutes
import KiwiLean.R398.PeelTileClosure

/-!
# Lifting a continuum in the closed tiled domain

Take all closed hexagons meeting the continuum. If the set of sites
split into two walk components, the corresponding tile unions would
be a separation. Even at a corner any two incident sites are adjacent.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

def shadow (V : Set Site) (K : Set ℂ) := {x | x ∈ V ∧ ∃ z ∈ K, z ∈ tile x}

variable {V S : Set Site} {p q : Site} {m n : Mid}
variable {K : Set ℂ}

theorem shadow_walk (sub : K ⊆ closure (tileRegion V)) (conn : IsPreconnected K)
    (hp : p ∈ shadow V K) (hq : q ∈ shadow V K) : Walk (shadow V K) p q := by
  let S := shadow V K
  let A := {x | Walk S p x}
  let B := S \ A
  by_contra off
  have cov : K ⊆ unionTiles A ∪ unionTiles B := by
    intro z hz
    obtain ⟨x,hx,hit⟩ := mem_union.mp (show z ∈ unionTiles V by rw [← closure_tiles];exact sub hz)
    by_cases mem : x ∈ A
    · exact Or.inl (mem_union.mpr ⟨x,mem,hit⟩)
    exact Or.inr (mem_union.mpr ⟨x,⟨⟨hx,z,hz,hit⟩,mem⟩,hit⟩)
  obtain ⟨u,hu,up⟩ := hp.2
  obtain ⟨v,hv,vq⟩ := hq.2
  have meet := isPreconnected_closed_iff.mp conn _ _ (closed_all A) (closed_all B) cov
    ⟨u,hu,mem_union.mpr ⟨p,Walk.refl hp,up⟩⟩
    ⟨v,hv,mem_union.mpr ⟨q,⟨hq,off⟩,vq⟩⟩
  obtain ⟨z,_,za,zb⟩ := meet
  obtain ⟨i,hi,zi⟩ := mem_union.mp za
  obtain ⟨j,hj,zj⟩ := mem_union.mp zb
  apply hj.2
  rcases touching zi zj with eq|e
  · exact eq ▸ hi
  exact Walk.tail hi e hj.1

theorem point_face (inc : face₀ m=p ∨ face₁ m=p) : point m ∈ tile p := by
  rcases inc with rfl|rfl
  · exact middle_tile (faces_adjacent m)
  · rw [point,middle_swap]
    exact middle_tile (adjacent_symm (faces_adjacent m))

theorem Active.point_closed (hm : Active V m) : point m ∈ closure (tileRegion V) := by
  obtain ⟨p,hp,inc⟩ := hm.face_exists
  exact tile_subset_closure hp (point_face inc)

theorem shadow_probe (hm : Active V m) (hn : Active V n)
    (sub : K ⊆ closure (tileRegion V)) (conn : IsPreconnected K)
    (left : point m ∈ K) (right : point n ∈ K) :
    ∃ P : Probe (graph V) (middleVertex hm) (middleVertex hn), P.sites ⊆ rim V (shadow V K) := by
  obtain ⟨p,hp,start⟩ := hm.face_exists
  obtain ⟨q,hq,stop⟩ := hn.face_exists
  have a : p ∈ shadow V K := ⟨hp,_,left,point_face start⟩
  have b : q ∈ shadow V K := ⟨hq,_,right,point_face stop⟩
  exact rim_probe hm hn (fun _ x => x.1) (shadow_walk sub conn a b) start stop

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
