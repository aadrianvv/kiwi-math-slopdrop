import KiwiLean.R404.RingReplicaExteriorEscape
/-! # Escape beyond any physical radius from the actual rough outer boundary
Even points on a shared edge of the source's outside layer can escape any closed
protected set lying inside the original open domain with positive clearance. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Metric Complex KiwiLean.R404.Triangular
theorem outside_open_escape {V:Set Site} (dom:Domain V) {E:Set ℂ} (inside:E⊆tileRegion V)
    {z:ℂ} (outside:z∉tileRegion V) (R:ℝ):
    ∃ K:Set ℂ,IsCompact K ∧ IsPreconnected K ∧ z∈K ∧ K⊆Eᶜ ∧ ∃w∈K,R<‖w‖ := by
  obtain ⟨x,xe,zx⟩:=mem_union.mp (show z∈unionTiles Vᶜ by rwa [←outside_tiles])
  obtain ⟨y,step,far⟩:=dom.2.2.2 x xe R
  have keep:tileRegion Vᶜ⊆Eᶜ:=by
    intro w hw he
    exact disjoint_left.mp (Banks.disjoint (show Disjoint Vᶜ V from disjoint_compl_left)) hw (inside he)
  have p := (Banks.join_spoke xe zx keep (fun ze=>outside (inside ze))).symm.trans ((Banks.join_walk step).mono keep)
  let K:=range p.somePath
  exact ⟨K,isCompact_range p.somePath.continuous,isPreconnected_range p.somePath.continuous,
    ⟨0,p.somePath.source⟩,range_subset_iff.mpr p.somePath_mem,center y,⟨1,p.somePath.target⟩,by rwa [center_norm]⟩
#print axioms outside_open_escape
end KiwiLean.R398.Arm.Transform.Stop.Peel
