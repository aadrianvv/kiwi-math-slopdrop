import KiwiLean.R400.BEReflectedDisk
import KiwiLean.R400.BEMobiusArc
import KiwiLean.R400.BERealBarrier

/-!
# The strict numerical estimate for the actual BE quadrilateral

The squared shifted disk coordinate realizes the two arcs. Its zero
lies on the open real seam, which is enough by the uniform rational
barrier. Neither an exact center value nor a numerical conformal map
is an input to the estimate.
-/

namespace KiwiLean.R400.BEPhaseBound

open Complex Set BEClosedInverse FixedMuBarrier FixedMuDomain
open ReflectedSlit BEFiniteFrontier BECuspCharts UpperExtremal
open BESlitDiskInverse BEModelInverse RealSeamReflection BEReflectedDisk
open FixedMuArithmetic FixedMuComparison FixedMuArcChart FixedMuBoundFromChart
open FixedMuBEParameter BERealBarrier BEMobiusArc
noncomputable section

def square (a : ℝ) (G : ℂ → ℂ) (z : ℂ) : ℂ := (sourceShift (coveringParameter a) (coord G z))^2

variable {a : ℝ} {φ : NormalizedQuadrilateral a} {G : ℂ → ℂ} (ha : 1 < a) (d : Data a φ G)

include ha d

theorem square_chart : ArcChart (beArcEndpoint a) (square a G) := by
  let μ := coveringParameter a
  obtain ⟨lo, hi⟩ := coveringParameter_bounds ha
  constructor
  · intro z hz
    have ag := coord_analytic d z hz
    exact (((ag.add analyticAt_const).div (analyticAt_const.add (analyticAt_const.mul ag))
      (denom lo hi (coord_bounded d (model_subset_closed hz)))).pow 2)
  · intro z hz
    have h : ‖sourceShift μ (coord G z)‖ < 1 := sourceShift_mapsTo lo.le hi (coord_disk d hz)
    change ‖(sourceShift μ (coord G z))^2‖ < 1
    rw [norm_pow]
    nlinarith [norm_nonneg (sourceShift μ (coord G z))]
  · have c := coord_cont d
    exact ((c.add continuousOn_const).div (continuousOn_const.add (continuousOn_const.mul c))
      (fun _ hz => denom lo hi (coord_bounded d hz))).pow 2
  · intro z hz edge
    obtain ⟨unit, x, large, re, _, left⟩ := coord_wall d hz (Or.inl edge)
    obtain ⟨norm, small, _⟩ := arcs ha unit large re
    exact ⟨norm, small (left.mp edge)⟩
  · intro z hz edge
    obtain ⟨unit, x, large, re, ne, left⟩ := coord_wall d hz (Or.inr edge)
    obtain ⟨norm, _, big⟩ := arcs ha unit large re
    have right : -a < x := by
      by_contra! h
      have zero := left.mpr (lt_of_le_of_ne h ne)
      rcases edge with eq | eq
      · linarith
      · rw [involution_re, zero, zero_div] at eq
        exact zero_ne_one eq
    exact ⟨norm, big right⟩

theorem zero_on_seam : ∃ x : ℝ, 1/2 < x ∧ x < 1 ∧ square a G (x:ℂ) = 0 := by
  let q := coveringPhase a
  let μ := coveringParameter a
  obtain ⟨lo, hi⟩ := phase_bounds ha
  obtain ⟨pos, small⟩ := coveringParameter_bounds ha
  let u := ((-q:ℝ):ℂ)
  let w := φ.chart u
  obtain ⟨real, low, high⟩ := d.base (-q) (by unfold q; linarith) (by unfold q; linarith)
  change w.im = 0 at real
  change 1 < w.re at low
  change w.re < 2 at high
  let x := w.re / 2
  have two : 2*(x:ℂ) = w := by
    apply Complex.ext
    · simp [mul_re, x]; ring
    · simp [mul_im, real]
  have pre : G w = u := d.pre u (show 0 ≤ u.im by simp [u])
  have tcap : ((-μ:ℝ):ℂ) ∈ cap := by
    refine ⟨?_, by simp⟩
    rw [norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos pos]
    exact small.le
  have e : 2*((-μ:ℝ):ℂ) = u*(1+((-μ:ℝ):ℂ)^2) := by
    have h : 2*(-μ) = -q*(1+(-μ)^2) := by
      change 2*(-coveringParameter a) = -coveringPhase a*(1+(-coveringParameter a)^2)
      linear_combination -(shift_eq ha)
    unfold u
    exact_mod_cast h
  have root : branch u = ((-μ:ℝ):ℂ) :=
    branch_unique (show u ∈ closedUpper from (show 0 ≤ u.im by simp [u])) tcap e
  refine ⟨x, by unfold x; linarith, by unfold x; linarith, ?_⟩
  have up : 0 ≤ (x:ℂ).im := by simp
  rw [square, coord, reflectReal_eq_of_nonneg up, top, two, pre, root, sourceShift, ofReal_neg]
  simp [μ]

theorem parameter_small : coveringParameter a < 1/39 := by
  let p := beArcEndpoint a
  let v := square a G
  have unit := beArcEndpoint_unit a
  have data := chartDirichlet_data_unpointed unit (beArcEndpoint_upper ha) (square_chart ha d)
  obtain ⟨x, lo, hi, zero⟩ := zero_on_seam ha d
  have value : chartDirichlet p v (x:ℂ) = 2 * (Real.arccos p.re / (2 * Real.pi)) := by
    change chartDirichlet (beArcEndpoint a) (square a G) (x:ℂ) =
      2 * (Real.arccos (beArcEndpoint a).re / (2 * Real.pi))
    rw [chartDirichlet, zero, arcQuotient_zero unit, normalizedAngle, unit, div_one]
    field_simp [Real.pi_ne_zero]
  have cmp : centerValue ≤ 2 * (Real.arccos (beArcEndpoint a).re / (2 * Real.pi)) :=
    (barrier_on_interval lo.le hi.le).trans
      ((sourceW_le_Dirichlet data (model_real lo hi)).trans_eq value)
  let omega := phaseAngle a / Real.pi
  obtain ⟨anglePos, angleSmall⟩ := phaseAngle_range ha
  have omegaPos : 0 < omega := div_pos anglePos Real.pi_pos
  have omegaSmall : omega < 1/2 := (div_lt_iff₀ Real.pi_pos).2 (by linarith)
  rw [beArcEndpoint_arccos ha] at cmp
  have cancel : 2 * phaseAngle a / (2 * Real.pi) = omega := by
    unfold omega
    field_simp [Real.pi_ne_zero]
  rw [cancel] at cmp
  rw [← slitParameter_of_phaseAngle ha]
  exact coveringParameter_lt_of_comparison omega omegaPos omegaSmall cmp

end
end KiwiLean.R400.BEPhaseBound
