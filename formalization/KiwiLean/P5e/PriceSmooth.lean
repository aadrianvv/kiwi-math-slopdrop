import KiwiLean.P5e.PriceSphereMean
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! A function satisfying the local spherical mean-value identity agrees
on each sufficiently small neighbourhood with a smooth convolution.
The bump is applied to squared radius, so no regularity of the norm at
the origin and no isotropy of an abstract bump family are assumed. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory Set Metric Filter
open scoped Convolution Topology
noncomputable section
set_option maxHeartbeats 800000

variable {d : ℕ} [Nonempty (Fin d)] {K : Set (Space d)} {f : Space d → ℝ}

private theorem radial_cancel (h : SphereMean K f) (z : Space d) {R : ℝ}
    (hR : closedBall z R ⊆ Kᶜ) (b : ℝ → ℝ)
    (hb : ∀ r : ℝ, R ≤ r → b (r^2) = 0) :
    (∫ y : Space d, b (‖y‖^2) * (f (z-y) - f z)) = 0 := by
  rw [← integral_neg_eq_self]
  simp only [norm_neg,sub_neg_eq_add]
  refine sphere_cancel (fun r hr ↦ ?_)
  have hu (u : sphere (0 : Space d) 1) : ‖r • u.val‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.mp u.property,mul_one]
  simp_rw [hu, integral_const_mul]
  rcases le_total r R with hl|hl
  · rw [h z r hr ((closedBall_subset_closedBall hl).trans hR),mul_zero]
  · rw [hb r hl,zero_mul]

private theorem radial_identity (h : SphereMean K f) (hf : Continuous f)
    (z : Space d) {R : ℝ} (hR : closedBall z R ⊆ Kᶜ) (b : ℝ → ℝ)
    (hb : ∀ r : ℝ, R ≤ r → b (r^2) = 0)
    (hg : Continuous (fun y : Space d ↦ b (‖y‖^2)))
    (hs : HasCompactSupport (fun y : Space d ↦ b (‖y‖^2))) :
    ((fun y : Space d ↦ b (‖y‖^2)) ⋆ f) z =
      (∫ y : Space d, b (‖y‖^2)) * f z := by
  have hfx : Continuous (fun y : Space d ↦ f (z-y)) := hf.comp (continuous_const.sub continuous_id)
  have hi : Integrable (fun y : Space d ↦ b (‖y‖^2) * f (z-y)) :=
    (hg.mul hfx).integrable_of_hasCompactSupport
      (hs.mul_right (f' := fun y ↦ f (z-y)))
  have hj : Integrable (fun y : Space d ↦ b (‖y‖^2) * f z) :=
    (hg.integrable_of_hasCompactSupport hs).mul_const (f z)
  have he := radial_cancel h z hR b hb
  simp only [mul_sub] at he
  rw [integral_sub hi hj,integral_mul_const] at he
  exact sub_eq_zero.mp he

theorem SphereMean.smooth_order (n : ℕ∞) (h : SphereMean K f)
    (hk : IsClosed K) (hf : Continuous f) : ContDiffOn ℝ n f Kᶜ := by
  intro x hx
  obtain ⟨r,hr,hB⟩ := nhds_basis_closedBall.mem_iff.mp (hk.isOpen_compl.mem_nhds hx)
  let R := r/2
  have hR : 0 < R := half_pos hr
  let b : ContDiffBump (0:ℝ) := ⟨R^2/2,R^2,by positivity,half_lt_self (by positivity)⟩
  let g (y : Space d) := b (‖y‖^2)
  have hb (s : ℝ) (hs : R ≤ s) : b (s^2) = 0 := by
    apply b.zero_of_le_dist
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hR.le hs 2
  have hg : ContDiff ℝ n g := b.contDiff.comp (contDiff_norm_sq ℝ)
  have hs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space d) R) (fun y hy ↦ ?_)
    exact hb _ (le_of_not_ge (by simpa only [mem_closedBall,dist_zero_right] using hy))
  have hz : g 0 ≠ 0 := by
    unfold g
    rw [norm_zero,zero_pow (by decide : 2 ≠ 0),
      b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
    exact one_ne_zero
  have hp : 0 < ∫ y, g y :=
    hg.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun _ ↦ b.nonneg) hz
  have hu : ContDiff ℝ n (g ⋆ f) :=
    hs.contDiff_convolution_left _ hg hf.locallyIntegrable
  refine ((hu.div_const (∫ y, g y)).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [ball_mem_nhds x hR] with z hz
  have hsub : closedBall z R ⊆ Kᶜ := by
    refine (closedBall_subset_closedBall' ?_).trans hB
    have hzx : dist z x < R := hz
    change r/2 + dist z x ≤ r
    change dist z x < r/2 at hzx
    linarith only [hzx]
  have he : (g ⋆ f) z = (∫ y, g y) * f z := radial_identity h hf z hsub b hb hg.continuous hs
  change f z = (g ⋆ f) z / (∫ y, g y)
  rw [he,mul_div_cancel_left₀ _ hp.ne']

theorem SphereMean.smooth (h : SphereMean K f) (hk : IsClosed K) (hf : Continuous f) :
    ContDiffOn ℝ 2 f Kᶜ :=
  h.smooth_order 2 hk hf

#print axioms SphereMean.smooth
end
end KiwiLean.P5e.Cone.Mesh