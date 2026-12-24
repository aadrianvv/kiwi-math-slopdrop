import KiwiLean.P5e.SpectralTraceHaar
import KiwiLean.P5e.SpectralMaximum
import KiwiLean.P5e.PriceSphereMean

/-! Classical Laplace harmonicity implies the full sphere mean for
all closed balls inside the open cone complement. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory Metric Set InnerProductSpace Laplacian Caps
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} [Nonempty (Fin d)] {K : Set (Space d)} {f : Space d → ℝ}

theorem sphere_normalized_iff (hf : Continuous f) (z : Space d) (r : ℝ) :
    (∫ u : Surface (Space d), (f (z + r • u.val) - f z)
      ∂(volume : Measure (Space d)).toSphere) = 0 ↔
    (∫ u : Surface (Space d), f (z + r • u.val) ∂angle (Space d)) = f z := by
  let G := fun u : Surface (Space d) ↦ f (z + r • u.val)
  have hc : Continuous G := by unfold G; fun_prop
  have hp : 0 < (((volume : Measure (Space d)).toSphere univ)⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)))
  have he : (∫ u, G u - f z ∂angle (Space d)) = (∫ u, G u ∂angle (Space d)) - f z := by
    rw [integral_sub (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _),integral_const,probReal_univ,one_smul]
  change _ ↔ (∫ u, G u ∂angle (Space d)) = f z
  have hd : (∫ u, G u ∂angle (Space d)) = f z ↔
      (∫ u, G u ∂angle (Space d)) - f z = 0 := sub_eq_zero.symm
  rw [hd,← he,angle,integral_smul_measure,smul_eq_mul,
    mul_eq_zero,or_iff_right hp.ne']

theorem sphereMean_of_harmonic (hf : Continuous f) (h : HarmonicOnNhd f Kᶜ) :
    SphereMean K f := by
  intro z r hr hs
  rw [sphere_normalized_iff hf]
  have hh := radial_harmonic (h.mono (ball_subset_closedBall.trans hs)) hf
  have he := radial_maximum hr (radial_continuous hf z) hh
    (c := ∫ u : Surface (Space d), f (z + r • u.val) ∂angle (Space d))
    (fun _ hx ↦ radial_sphere (show Continuous (fun y ↦ f (z + y)) by fun_prop) hr hx)
  rw [radial_zero,add_zero] at he
  exact he.symm

theorem SphereMean.center (h : SphereMean K f) (hf : Continuous f)
    {z : Space d} {r : ℝ} (hr : 0 < r) (hs : closedBall z r ⊆ Kᶜ)
    (hc : ContDiffOn ℝ 2 f (ball z r)) : Δ f z = 0 := by
  apply radial_center hc hf hr
  filter_upwards [ball_mem_nhds (0 : Space d) hr] with x hx
  by_cases he : x = 0
  · rw [he,radial_zero,add_zero]
  have hp := norm_pos_iff.mpr he
  have hu : ‖x‖ < r := by simpa [mem_ball] using hx
  rw [radial_sphere (show Continuous (fun y ↦ f (z + y)) by fun_prop) hp
    (mem_sphere_zero_iff_norm.mpr rfl)]
  exact (sphere_normalized_iff hf z ‖x‖).mp
    (h z _ hp ((closedBall_subset_closedBall hu.le).trans hs))

#print axioms sphereMean_of_harmonic
#print axioms SphereMean.center
end
end KiwiLean.P5e.Cone.Mesh
