import KiwiLean.R404.DriveArcFresh
import KiwiLean.R404.TileCharts

/-! Exterior neighbors of every finite domain form a connected
set of lattice sites. Follow the frontier of its actual tile chart. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

namespace Collar

variable {x y : Site}

def wall (V : Set Site) := {y | y ∉ V ∧ ∃ x ∈ V, adjacent x y}

theorem border (dom : Domain V) : IsPreconnected (frontier (tileRegion V)) := by
  obtain ⟨D⟩ := TileDomain.Mapping.domain_charts V dom
  let F : Pointed V := ⟨D,1,norm_one⟩
  have eq : frontier (tileRegion V) = Set.range F.edge :=
    Subset.antisymm (fun z hz => ⟨_,F.edge_offset hz⟩)
      (by rintro _ ⟨t,rfl⟩;exact F.edge_mem t)
  rw [eq]
  exact (isConnected_range F.edge_cont).isPreconnected

theorem boundary_neighbor (hx : x ∈ wall V) :
    (frontier (tileRegion V) ∩ tile x).Nonempty := by
  obtain ⟨out,y,hy,ad⟩ := hx
  exact ⟨_,edge_frontier hy out ad,by rw [middle_swap];exact middle_tile (adjacent_symm ad)⟩

theorem connected (dom : Domain V) (hx : x ∈ wall V) (hy : y ∈ wall V) : Walk (wall V) x y := by
  let S := {z | Walk (wall V) x z}
  let T := wall V \ S
  obtain ⟨a,ma,ta⟩ := boundary_neighbor hx
  obtain ⟨b,mb,tb⟩ := boundary_neighbor hy
  by_contra fail
  have sub : frontier (tileRegion V) ⊆ unionTiles S ∪ unionTiles T := by
    intro w h
    rw [frontier_tiles] at h
    obtain ⟨u,hu,tu⟩ := mem_union.mp h.1
    obtain ⟨v,hv,tv⟩ := mem_union.mp h.2
    have mem : v ∈ wall V := ⟨hv,u,hu,(touching tu tv).resolve_left (fun eq => hv (eq ▸ hu))⟩
    by_cases c : v ∈ S
    · exact Or.inl (mem_union.mpr ⟨v,c,tv⟩)
    exact Or.inr (mem_union.mpr ⟨v,⟨mem,c⟩,tv⟩)
  obtain ⟨z,_,p,q⟩ := isPreconnected_closed_iff.mp (border dom) (unionTiles S) (unionTiles T)
    (closed_all _) (closed_all _) sub
    ⟨a,ma,mem_union.mpr ⟨x,Walk.refl hx,ta⟩⟩ ⟨b,mb,mem_union.mpr ⟨y,⟨hy,fail⟩,tb⟩⟩
  obtain ⟨u,hu,tu⟩ := mem_union.mp p
  obtain ⟨v,⟨hv,no⟩,tv⟩ := mem_union.mp q
  exact no ((show Walk (wall V) x u from hu).tail
    ((touching tu tv).resolve_left (fun eq => no (eq ▸ hu))) hv)

#print axioms connected

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
