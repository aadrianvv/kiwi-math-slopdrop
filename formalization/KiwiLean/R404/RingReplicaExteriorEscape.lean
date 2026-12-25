import KiwiLean.R398.PeelSquarePaths
import Mathlib.Topology.MetricSpace.Thickening
/-! # The complement of the source's *closed* hexagon patch has genuine positive-clearance escape
The distinction between the complement of an open domain and of its closure
matters when constructing actual lattice replicas. Every outside point escapes
beyond each specified radius along a compact connected continuum whose positive
thickening is disjoint from every source hex, including all exposed sides. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Metric Complex KiwiLean.R404.Triangular
theorem outside_closed_tiles (V:Set Site) : (unionTiles V)ᶜ=tileRegion Vᶜ := by
  simpa only [compl_compl] using (congrArg (fun A:Set ℂ=>Aᶜ) (outside_tiles Vᶜ)).symm
theorem compact_exterior_escape {V:Set Site} (dom:Domain V) {z:ℂ} (out:z∉unionTiles V) (R:ℝ):
    ∃ K:Set ℂ, IsCompact K ∧ IsPreconnected K ∧ z∈K ∧ (∃w∈K,R<‖w‖) ∧
      ∃e:ℝ,0<e ∧ Disjoint (cthickening e K) (unionTiles V) := by
  have zo:z∈tileRegion Vᶜ:=by rw [←outside_closed_tiles];exact out
  obtain ⟨x,ox,zx⟩:=mem_union.mp (show z∈unionTiles Vᶜ from interior_subset zo)
  obtain ⟨y,step,far⟩:=dom.2.2.2 _ ox R
  have p := (Banks.join_spoke ox zx Subset.rfl zo).symm.trans (Banks.join_walk step)
  let K:=range p.somePath
  have comp:IsCompact K:=isCompact_range p.somePath.continuous
  have stay:K⊆(unionTiles V)ᶜ:=by
    rw [outside_closed_tiles];exact range_subset_iff.mpr p.somePath_mem
  obtain ⟨e,ep,thick⟩:=comp.exists_cthickening_subset_open (closed_all V).isOpen_compl stay
  exact ⟨K,comp,isPreconnected_range p.somePath.continuous,⟨0,p.somePath.source⟩,
    ⟨center y,⟨1,p.somePath.target⟩,by rwa [center_norm]⟩,e,ep,disjoint_left.mpr fun _ h=>thick h⟩
#print axioms compact_exterior_escape
end KiwiLean.R398.Arm.Transform.Stop.Peel
