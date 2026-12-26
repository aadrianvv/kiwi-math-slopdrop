import KiwiLean.R404.DriveSquareMap
import KiwiLean.R404.DriveProbe

/-! Compact interior probes remain a definite distance from the
unit circle after projection. This uses the maximum modulus principle
on a fixed neighborhood of the probe. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square

theorem radial_zero : radial 0 = 0 := by
  have mem : (0:ℂ) ∈ Square.core 1 := by intro b;cases b <;> simp [coord]
  have h := scaled_limit mem
  simp only [scaled,expand,mul_zero,DiskMap.back_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem radial_interior {K : Set ℂ} (comp : IsCompact K) (conn : IsPreconnected K)
    (z : 0 ∈ K) (sub : K ⊆ Square.core 1) :
    ContinuousOn radial K ∧ ∃ d : ℝ, 0 < d ∧
      ∀ᶠ n in atTop, ∀ x ∈ K, ‖scaled n x‖ ≤ 1 - d := by
  obtain ⟨r,rp,room⟩ := comp.exists_cthickening_subset_open (core_open 1) sub
  let V := thickening r K
  have step : V ⊆ cthickening r K := thickening_subset_cthickening _ _
  have inner : K ⊆ V := self_subset_thickening rp _
  have fit := fits comp.cthickening room
  have lim := (uniform_scaled comp.cthickening room).mono step
  have smooth : DifferentiableOn ℂ radial V := by
    refine lim.tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_thickening
    filter_upwards [fit] with n ok
    apply (charts n).back.1.comp _ (ok.mono_left step)
    unfold expand
    fun_prop
  have bounded (x : ℂ) (hx : x ∈ V) : ‖radial x‖ ≤ 1 := by
    apply le_of_tendsto (scaled_limit (room (step hx))).norm
    filter_upwards [fit] with n ok
    exact (mem_ball_zero_iff.mp ((charts n).onto (ok (step hx)))).le
  have strict (x : ℂ) (hx : x ∈ V) : ‖radial x‖ < 1 := by
    by_contra! h
    have top : IsMaxOn (norm ∘ radial) V x := fun y hy => (bounded y hy).trans h
    have eq : ‖radial 0‖ = ‖radial x‖ := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (connected_thickening conn z rp) isOpen_thickening smooth hx top (inner z)
    rw [radial_zero,norm_zero] at eq
    linarith
  have cont := smooth.continuousOn.mono inner
  obtain ⟨x,hx,maximal⟩ := comp.exists_isMaxOn ⟨0,z⟩ cont.norm
  let d := (1-‖radial x‖)/2
  have p := strict _ (inner hx)
  have dp : 0 < d := by unfold d;linarith
  refine ⟨cont,d,dp,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim _ dp] with n close y hy
  have cmp : ‖radial y‖ ≤ ‖radial x‖ := maximal hy
  have near := close _ (inner hy)
  have dist := dist_triangle (scaled n y) (radial y) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (scaled n y)] at dist
  unfold d at *
  linarith only [cmp,near,dist]

#print axioms radial_interior

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
