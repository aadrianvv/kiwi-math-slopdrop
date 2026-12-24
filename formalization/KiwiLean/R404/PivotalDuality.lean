import KiwiLean.R404.PivotalBoundary
import KiwiLean.R404.PivotalPin

/-! # Exact complementary crossing in a marked tile domain

Trim the white sides before applying Hex. Finiteness of the board and
closedness of the tiles imply that, for a sufficiently small trim,
each contact of an expanded black side already meets the unexpanded
closed side. Thus no error in the angular endpoints is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

variable {V A B : Set Site} {D : Pointed V}

theorem stable_hits (D : Pointed V) (finite : V.Finite) {a b : ℝ} (ab : a ≤ b) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ x ∈ V,
      (∃ t ∈ Icc (a-η) (b+η), D.edge t ∈ tile x) → (∃ t ∈ Icc a b, D.edge t ∈ tile x) := by
  apply (eventually_all_finite finite).mpr
  intro x _
  by_cases hit : ∃ t ∈ Icc a b, D.edge t ∈ tile x
  · exact Eventually.of_forall (fun _ _ => hit)
  have miss (u : ℝ) (hu : u ∈ Icc a b) :
      ∃ r : ℝ, 0 < r ∧ ball u r ⊆ (D.edge ⁻¹' tile x)ᶜ := by
    exact Metric.isOpen_iff.mp ((tile_closed x).preimage D.edge_cont).isOpen_compl u
      (fun h => hit ⟨u,hu,h⟩)
  obtain ⟨r,rp,left⟩ := miss a (left_mem_Icc.mpr ab)
  obtain ⟨s,sp,right⟩ := miss b (right_mem_Icc.mpr ab)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds rp),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds sp)] with η er es
  rintro ⟨t,⟨low,high⟩,atT⟩
  rcases le_or_gt a t with l|l
  · rcases le_or_gt t b with m|m
    · exact ⟨t,⟨l,m⟩,atT⟩
    exact False.elim (right (show t ∈ ball b s by
      rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith only [m,sp,es,high]) atT)
  exact False.elim (left (show t ∈ ball a r by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [l,rp,er,low]) atT)

theorem black_cross (dom : Domain V) {z : Triple} (tip : Corner (D.edge 0)) (tag : Tagged D z)
    {ω : Config} (no : ω ∉ (D.quad dom z).event) :
    straddles D ((openSites ω)ᶜ ∩ V) (z 0) (z 1) (z 2) (2*π) := by
  have p := half_pos (tag.range 0).1
  have q := half_pos (sub_pos.mpr tag.next)
  obtain ⟨η,left,right,hp,hq,pos⟩ := ((stable_hits D dom.1 tag.first.le).and
    ((stable_hits D dom.1 (tag.range 2).2.le).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds p)).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds q)).and
    (self_mem_nhdsWithin : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η))))).exists
  have cover : V ⊆ (openSites ω ∩ V) ∪ ((openSites ω)ᶜ ∩ V) := by
    intro x hx
    by_cases h : x ∈ openSites ω
    · exact Or.inl ⟨h,hx⟩
    exact Or.inr ⟨h,hx⟩
  rcases chart_hex D cover
    (show η ≤ z 0-η by linarith only [hp])
    (show z 0-η ≤ z 1+η by linarith only [pos,tag.first])
    (show z 1+η ≤ z 2-η by linarith only [hq])
    (by linarith only [(tag.range 2).2,pos]) with yes|black
  · exact False.elim (no (trimmed_cross dom tip tag pos yes))
  rw [add_comm η (2*π)] at black
  obtain ⟨x,y,path,a,b⟩ := black
  exact ⟨x,y,path,left _ path.1.2 a,right _ path.target_mem.2 b⟩

#print axioms black_cross
end KiwiLean.R404.Triangular.PivotalAngle
