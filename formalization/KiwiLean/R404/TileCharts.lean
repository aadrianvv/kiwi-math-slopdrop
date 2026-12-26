import KiwiLean.R404.TileClosedDisk
import KiwiLean.R398.PeelGap

/-! Injectivity on the closed disk and unconditional existence
of normalized finite-domain charts. If a fiber had two boundary points,
the image of a separating diameter would miss the whole fiber. The
connected interior approach at the fiber value forbids this. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

variable {V : Set Site} {p g : ℂ → ℂ}

theorem Extended.injective (h : Extended V p g) : InjOn g (closedBall 0 1) := by
  intro u hu v hv eq
  by_contra ne
  have miss : g u ∉ tileRegion V := by
    intro m
    exact ne ((h.on_interior hu m).symm.trans
      ((congrArg p eq).trans (h.on_interior hv (eq ▸ m))))
  have un : ‖u‖ = 1 :=
    (mem_closedBall_zero_iff.mp hu).eq_or_lt.resolve_right
      fun e => miss (h.into (mem_ball_zero_iff.mpr e))
  have vn : ‖v‖ = 1 :=
    (mem_closedBall_zero_iff.mp hv).eq_or_lt.resolve_right
      fun e => miss (eq.symm ▸ h.into (mem_ball_zero_iff.mpr e))
  have reg : DiffContOnCl ℂ g (ball 0 1) :=
    ⟨h.back,by rw [closure_ball _ one_ne_zero];exact h.cont⟩
  have nz : g 0 ≠ g u := fun e => miss (e ▸ h.into (mem_ball_self zero_lt_one))
  obtain ⟨a,unit,low,high,x,y⟩ := separator reg nz un vn ne
  let L := closedBall (0:ℂ) 1 ∩ {z | side a z = 0}
  have ct : Continuous (side a) := by unfold side;fun_prop
  have comp : IsCompact L := (isCompact_closedBall _ _).inter_right
    (isClosed_eq ct continuous_const)
  have out : g u ∉ g '' L := by
    rintro ⟨w,⟨hw,k⟩,e⟩
    rcases (mem_closedBall_zero_iff.mp hw).eq_or_lt with m|m
    · rcases endpoints unit m k with rfl|rfl
      · exact x e
      exact y e
    exact miss (e ▸ h.into (mem_ball_zero_iff.mpr m))
  have closed := (comp.image_of_continuousOn (h.cont.mono inter_subset_left)).isClosed
  obtain ⟨δ,dp,avoid⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds out)
  obtain ⟨r,rp,rd,near⟩ := centered_ball (g u) dp
  obtain ⟨s,hs,ls⟩ := h.approach hu (isOpen_lt ct continuous_const) low rp
  obtain ⟨t,ht,gt⟩ := h.approach hv (isOpen_lt continuous_const ct) high rp
  rw [← eq] at ht
  have cp := ct.comp_continuousOn (h.direct.continuousOn.mono
    (inter_subset_left : tileRegion V ∩ ball (g u) r ⊆ tileRegion V))
  obtain ⟨w,m,k⟩ := (approach_preconnected V rp near).intermediate_value hs ht cp
    (show (0:ℝ) ∈ Icc (side a (p s)) (side a (p t)) from ⟨le_of_lt ls,le_of_lt gt⟩)
  exact avoid (ball_subset_ball rd m.2)
    ⟨p w,⟨ball_subset_closedBall (h.bij.mapsTo m.1),k⟩,h.left m.1⟩

theorem domain_charts : DomainCharts := by
  intro V dom
  obtain ⟨p,g,pair,cont⟩ := extended dom
  have h : Extended V p g := ⟨pair,cont⟩
  exact from_extension dom pair.zero pair.direct pair.bij pair.back pair.left cont
    ⟨h.sub,h.injective,h.onto⟩

#print axioms domain_charts

end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
