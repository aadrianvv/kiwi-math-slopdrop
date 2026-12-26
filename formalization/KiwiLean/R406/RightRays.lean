import KiwiLean.R406.ThreeRays
import KiwiLean.R406.RightFavors

/-! One imaginary half-axis has eventually large modulus. The one-points cannot be confined to a compact disk. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace ThreeRays
variable {g : ℂ → ℂ} (h : ThreeRays (Real.pi/2) g)
include h

theorem large_ray (o : OrderAtMost g 1) :
    ∃ ξ ∈ ({I,-I} : Set ℂ), ∀ᶠ t : ℝ in atTop, 1 < ‖g (ξ*t)‖ := by
  let F (z : ℂ) := g (z-1)
  have d : Differentiable ℂ F := h.entire.comp (differentiable_id.sub_const _)
  have ray : ∀ z, F z = 0 → ∃ x : ℝ, 0 < x ∧ z = x := by
    intro z b
    obtain ⟨x,hx,e⟩ := h.axis _ b
    exact ⟨x+1,by linarith,by push_cast;exact sub_eq_iff_eq_add.mp e⟩
  have inf : Set.Infinite {z | F z = 0} := by
    apply (h.many.image (show Function.Injective (fun z : ℂ => z+1) from
      fun _ _ he => add_right_cancel he).injOn).mono
    rintro _ ⟨z,hz,rfl⟩
    simpa [F] using hz
  exact PositiveRoots.favors ⟨F,d,ray,inf⟩ o (fun _ => rfl)

theorem far_one (R : ℝ) : ∃ z, R ≤ ‖z‖ ∧ g z = 1 := by
  have a : AnalyticOnNhd ℂ g univ := fun z _ => h.entire.analyticAt z
  have b : ∀ᶠ z in codiscreteWithin (univ : Set ℂ), g z ≠ 1 := by
    refine (a.eqOn_or_eventually_ne_of_preconnected
      (analyticOnNhd_const (v:=(1:ℂ))) isPreconnected_univ).resolve_left ?_
    intro E
    obtain ⟨z,hz⟩ := h.many.nonempty
    exact zero_ne_one ((show g z = 0 from hz).symm.trans (E (mem_univ z)))
  by_contra! contra
  have B : {z | g z ≠ 1} ∈ codiscreteWithin (closedBall (0:ℂ) R) :=
    (codiscreteWithin_mono (subset_univ _)) b
  apply h.ones
  apply ((isCompact_closedBall (0:ℂ) R).finite_sdiff_of_mem_codiscreteWithin B).subset
  intro z hz
  exact ⟨mem_closedBall_zero_iff.mpr (le_of_not_gt fun q => contra z q.le hz),fun l => l hz⟩

end ThreeRays
end KiwiLean.R406
