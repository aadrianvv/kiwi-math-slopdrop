import KiwiLean.P5e.RestartConditional
import KiwiLean.P5e.PlanarRotation

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece} {N : ℕ}


open KiwiLean.P5e.Pieces

theorem lag_increment (hB : BrownianMesh X μ B)
    (h : (B : Measure Piece).map (endpoint axes) = planar 1)
    {t : ℝ≥0} (ht : 0 < t) (ρ : ℝ) :
    (Law B).real {x | (t:ℝ≥0∞) < entrance x ∧
        ‖axes (x (2*t) - x t)‖ ≤ ρ * √(t:ℝ)} =
      (Law B).real {x | (t:ℝ≥0∞) < entrance x} *
        (planar 1).real {z | ‖z‖ ≤ ρ} := by
  let D := {z : Plane | ‖z‖ ≤ ρ}
  have hd : MeasurableSet D := (isClosed_le continuous_norm continuous_const).measurableSet
  have he := restart_window hB (const_stop t) (entrance_stop.survival t).decided ht
    (hd.preimage (endpoint_meas axes))
  rw [← Measure.map_apply (endpoint_meas axes) hd,h] at he
  have hh : {x : Path | (t:ℝ≥0∞) < entrance x ∧
      ‖axes (x (2*t) - x t)‖ ≤ ρ * √(t:ℝ)} =
      {x | (t:ℝ≥0∞) < entrance x} ∩
        (normWindow t ∘ fresh (fun _ => (t:ℝ≥0∞))) ⁻¹' (endpoint axes ⁻¹' D) := by
    ext x
    refine and_congr_right fun _ => ?_
    change ‖axes (x (2*t) - x t)‖ ≤ ρ * √(t:ℝ) ↔
      ‖axes (normWindow t (shift x (t:ℝ≥0∞).toNNReal) 1)‖ ≤ ρ
    rw [ENNReal.toNNReal_coe,normWindow_apply,time_one,mul_one,shift_apply,two_mul,
      map_smul,norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul,
      div_le_iff₀ (by positivity)]
  rw [measureReal_def,measureReal_def,measureReal_def,hh,he,ENNReal.toReal_mul]

#print axioms lag_increment


end
end KiwiLean.P5e.Restart
