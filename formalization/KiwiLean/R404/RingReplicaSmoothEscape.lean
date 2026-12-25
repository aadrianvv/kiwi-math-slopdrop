import KiwiLean.R404.RingReplicaPositiveEscape
import KiwiLean.R404.RingRimConvexEscape
import KiwiLean.R398.PeelTileLoss
/-! # Every compact interior convex chart room has true positive-clearance physical exterior access
Its boundary need not be star-shaped in physical coordinates. The proof exits
through a separating segment in the actual chart and then through exterior
hexagons of the ORIGINAL board, including if the segment ends on the true bank. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Metric Complex KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer
theorem physical_escape_of_convex_chart {V:Set Site} (dom:Domain V) (D:DiskMap V)
    {C:Set ℂ} (cv:Convex ℝ C) (comp:IsCompact C) (interior:C⊆ball (0:ℂ) 1)
    {z:ℂ} (outside:z∉D.map '' C) (R:ℝ) :
    ∃ K:Set ℂ,IsPreconnected K ∧ z∈K ∧ (∃w∈K,R<‖w‖) ∧
      ∃e:ℝ,0<e ∧ Disjoint (cthickening e K) (D.map '' C) := by
  let E:=D.map '' C
  have cont:=D.regular.2
  rw [closure_ball _ one_ne_zero] at cont
  have cE:IsCompact E:=comp.image_of_continuousOn (cont.mono (interior.trans ball_subset_closedBall))
  have stay:E⊆tileRegion V:=image_subset_iff.mpr fun _ h=>D.into (interior h)
  have find:∃K:Set ℂ, IsCompact K ∧ IsPreconnected K ∧ z∈K ∧ K⊆Eᶜ ∧ ∃w∈K,R<‖w‖:=by
    by_cases wall:z∉tileRegion V
    · exact outside_open_escape dom stay wall R
    have iz:z∈tileRegion V:=of_not_not wall
    let u:=D.project z
    have ud:u∈closedBall (0:ℂ) 1:=ball_subset_closedBall (D.onto iz)
    have zu:D.map u=z:=D.right (subset_closure iz)
    have bad:u∉C:=fun h=>outside ⟨u,h,zu⟩
    obtain ⟨ξ,xi,fit,free⟩:=rim_convex_escape cv comp.isClosed ud bad
    let F:=D.map '' segment ℝ u ξ
    have segmentC:IsCompact (segment ℝ u ξ):=by
      rw [segment_eq_image ℝ u ξ];exact isCompact_Icc.image (by fun_prop)
    have compactF:IsCompact F:=segmentC.image_of_continuousOn (cont.mono fit)
    have pre:IsPreconnected F:=(convex_segment (𝕜:=ℝ) u ξ).isPreconnected.image _ (cont.mono fit)
    have no:F⊆Eᶜ:=by
      rintro _ ⟨v,hv,rfl⟩ ⟨k,hk,h⟩
      have same:=congrArg D.project h
      rw [D.left (ball_subset_closedBall (interior hk)),D.left (fit hv)] at same
      exact disjoint_left.mp free hv (same ▸ hk)
    obtain ⟨L,compactL,joined,common,away,far⟩:=outside_open_escape dom stay (D.boundary xi) R
    have endpt:D.map ξ∈F:=⟨ξ,right_mem_segment ℝ _ _,rfl⟩
    exact ⟨F∪L,compactF.union compactL,IsPreconnected.union _ endpt common pre joined,
      .inl ⟨u,left_mem_segment ℝ _ _,zu⟩,union_subset no away,by rcases far with ⟨w,wl,fw⟩;exact ⟨w,.inr wl,fw⟩⟩
  obtain ⟨K,cp,join,kz,free,far⟩:=find
  obtain ⟨e,ep,pad⟩:=cp.exists_cthickening_subset_open cE.isClosed.isOpen_compl free
  exact ⟨K,join,kz,far,e,ep,disjoint_left.mpr fun _ h=>pad h⟩
#print axioms physical_escape_of_convex_chart
end KiwiLean.R398.Arm.Transform.Stop.Peel
