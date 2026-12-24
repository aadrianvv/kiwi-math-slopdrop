import KiwiLean.P4e.LastZeroEvent
import KiwiLean.P4e.PeakMean

/-! Fractional Brownian last zero near one, with explicit leading
constant and relative error of order x ^ min(H, 1-H). -/
namespace KiwiLean.P4e
open Filter MeasureTheory ProbabilityTheory KiwiLean.P4b
open scoped unitInterval Topology
noncomputable section

variable {H : ℝ} (F : FBM H)

def lastZeroTail (x : ℝ) :=
  F.μ.real {ω | 1-x ≤ lastZero (F.block 1 ω)}

def lastZeroConstant := Real.sqrt (2 / Real.pi) * meanPeak F

def errorConstant := 32 * phi * (2 + ∫ ω, ‖F.block 1 ω‖^2 ∂F.μ)

theorem lastZeroConstant_pos (hH : 0 < H) : 0 < lastZeroConstant F :=
  mul_pos (by positivity) (meanPeak_pos F hH)

theorem errorConstant_pos : 0 < errorConstant F := by
  have hp := phi_pos
  have hi : 0 ≤ ∫ ω, ‖F.block 1 ω‖^2 ∂F.μ := integral_nonneg (fun _ ↦ sq_nonneg _)
  unfold errorConstant
  positivity

theorem phi_eq : 2 * phi = Real.sqrt (2 / Real.pi) := by
  rw [phi, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  field_simp
  nlinarith

namespace Window
variable (w : Window) (B : FBM w.H)

theorem zero_integral :
    lastZeroTail B w.x = ∫ ω, sectionMass w.scale (w.residual (B.block 1 ω)) ∂B.μ := by
  have h := independent_zero_event (w.anchor.measurable.comp (B.block_measurable 1))
    (w.residual.measurable.comp (B.block_measurable 1)) (w.residual_independent B)
    (w.anchor_law B) w.scale_pos
  refine Eq.trans ?_ h
  apply congrArg B.μ.real
  ext ω
  exact (lastZero_ge_iff (sub_pos.mpr w.xlt) _).trans (w.late_zero_iff _)

theorem leading_integral :
    lastZeroConstant B * w.scale = ∫ ω, phi * w.scale * width (w.step (B.block 1 ω)) ∂B.μ := by
  have hw : Continuous width := continuous_peak.add (continuous_peak.comp continuous_neg)
  have he := integral_eq_of_maps ((B.block_law 1).map_fun w.step)
    (B.block_law 1) (w.step_law B) width hw
  rw [integral_const_mul,he,expected_width, lastZeroConstant,← phi_eq]
  ring

theorem zero_error :
    |lastZeroTail B w.x - lastZeroConstant B * w.scale| ≤ errorConstant B * w.scale * w.rho := by
  let D := fun ω ↦ w.step (B.block 1 ω)
  let V := fun ω ↦ w.anchor (B.block 1 ω)
  let g := fun ω ↦ sectionMass w.scale (w.residual (B.block 1 ω))
  let p := fun ω ↦ phi * w.scale * width (D ω)
  let b := fun ω ↦ 1 + ‖D ω‖^2 + V ω * V ω
  have hd : HasGaussianLaw D B.μ := (B.block_law 1).map_fun w.step
  have hv : HasGaussianLaw V B.μ := (B.block_law 1).map_fun w.anchor
  have hg : Integrable g B.μ :=
    integrable_sectionMass _ (w.residual.measurable.comp (B.block_measurable 1))
  have hp : Integrable p B.μ := (integrable_width hd).const_mul _
  have hV : Integrable (fun ω ↦ V ω * V ω) B.μ := hv.memLp_two.integrable_mul hv.memLp_two
  have hD : Integrable (fun ω ↦ 1 + ‖D ω‖^2) B.μ :=
    (integrable_const _).add (integrable_square hd)
  have hb : Integrable b B.μ := hD.add hV
  have hI : (∫ ω, b ω ∂B.μ) = 2 + ∫ ω, ‖B.block 1 ω‖^2 ∂B.μ := by
    have hs := integral_eq_of_maps hd (B.block_law 1) (w.step_law B)
      (fun f ↦ ‖f‖^2) (by fun_prop)
    have hV' : (∫ ω, V ω * V ω ∂B.μ) = 1 := w.anchor_second B
    unfold b
    rw [integral_add hD hV,integral_add (integrable_const _) (integrable_square hd),hs,hV']
    simp
    ring
  rw [w.zero_integral B,w.leading_integral B]
  change |(∫ ω, g ω ∂B.μ) - ∫ ω, p ω ∂B.μ| ≤ _
  rw [← integral_sub hg hp]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ ω, 32*phi*w.scale*w.rho * b ω ∂B.μ := by
      apply integral_mono (hg.sub hp).abs (hb.const_mul _)
      intro ω
      simpa only [g,p,b,D,V,pow_two,Pi.abs_apply,Pi.sub_apply] using
        w.residual_error (B.block 1 ω)
    _ = _ := by
      rw [integral_const_mul,hI,errorConstant]
      ring

end Window

/-- At the endpoint one, the last zero has a different power from the
endpoint zero. This statement includes the explicit relative saving. -/
theorem last_zero_at_one (hH : 0 < H) (hH' : H < 1) :
    0 < lastZeroConstant F ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
      |lastZeroTail F x / (lastZeroConstant F * x^H) - 1| ≤ C * x ^ min H (1-H) := by
  have hD := lastZeroConstant_pos F hH
  refine ⟨hD, errorConstant F / lastZeroConstant F, div_pos (errorConstant_pos F) hD, ?_⟩
  have hr : 0 < min H (1-H) := lt_min hH (sub_pos.mpr hH')
  have hl : Tendsto (fun x : ℝ ↦ x ^ min H (1-H)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hr.ne'] using
      (Real.continuous_rpow_const hr.le).continuousWithinAt
        (x := (0:ℝ)) (s := Set.Ioi 0) |>.tendsto
  filter_upwards [hl.eventually_lt_const (by norm_num : (0:ℝ) < 1/8),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with x hρ hx hx'
  let w : Window := ⟨H,x,hH,hH',hx,hx',hρ.le⟩
  have he : |lastZeroTail F x - lastZeroConstant F * x^H| ≤
      errorConstant F * x^H * x ^ min H (1-H) := w.zero_error F
  have hpos : 0 < lastZeroConstant F * x^H := mul_pos hD w.scale_pos
  rw [div_sub_one hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  refine he.trans (le_of_eq ?_)
  field_simp

#print axioms Window.zero_error
#print axioms last_zero_at_one
end
end KiwiLean.P4e
