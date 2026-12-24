import KiwiLean.P5e.RestartDCone
import KiwiLean.P5d.FiniteGaussian

namespace KiwiLean.P5e.RestartD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

/-- The canonical unit endpoint has its defining Gaussian law,
including for singular covariance. -/
theorem endpoint_stepLaw (S : Matrix (Fin d) (Fin d) ℝ) :
    (wiener S : Measure (Piece d)).map (fun w => w 1) =
      (stepLaw S : Measure (VectorD d)) := by
  have hw : (fun w : Piece d => w 1) =ᵐ[(wiener S : Measure (Piece d))]
      normalizedIncrement 0 0 := by
    filter_upwards [(wiener_spec S).start] with w hw
    have he : meshNode 0 (0 : Fin (0+1)).succ = 1 := by
      apply Subtype.ext
      norm_num [meshNode]
    have hz : meshNode 0 (0 : Fin (0+1)).castSucc = 0 := by
      apply Subtype.ext
      norm_num [meshNode]
    simp only [normalizedIncrement,meshSample,he,hz,hw]
    simp
  have hh : HasLaw (fun f b => normalizedIncrement 0 b f) (packet (stepLaw S) (0+1))
      (wiener S : Measure (Piece d)) :=
    ⟨(measurable_pi_iff.mpr (normalizedIncrement_measurable 0)).aemeasurable,
      increment_packet (wiener_grid S 0)⟩
  rw [Measure.map_congr hw]
  exact ((measurePreserving_eval
    (fun _ : Fin (0+1) => (stepLaw S : Measure (VectorD d))) 0).hasLaw.comp hh).map_eq

abbrev toEuclidean (d : ℕ) : VectorD d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap

theorem endpoint_euclidean (S : Matrix (Fin d) (Fin d) ℝ) :
    (wiener S : Measure (Piece d)).map (fun w => toEuclidean d (w 1)) =
      multivariateGaussian 0 S := by
  change (wiener S : Measure (Piece d)).map
    (toEuclidean d ∘ (fun w : Piece d => w 1)) = _
  rw [← Measure.map_map (toEuclidean d).continuous.measurable
    (continuous_eval_const _).measurable,endpoint_stepLaw]
  change ((multivariateGaussian 0 S).map (EuclideanSpace.equiv (Fin d) ℝ)).map
    (toEuclidean d) = _
  have hid : toEuclidean d ∘ (EuclideanSpace.equiv (Fin d) ℝ) = id := by
    funext x
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply x
  rw [Measure.map_map (toEuclidean d).continuous.measurable
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable,hid,Measure.map_id]

abbrev standard (d : ℕ) := wiener (1 : Matrix (Fin d) (Fin d) ℝ)

theorem standardLaw (v : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsClosed K) :
    Cone.DeterministicLaw (Law (standard d)) (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (project (toEuclidean d)) v K (survives (toEuclidean d) v K) := by
  have h := deterministicLaw (wiener_spec (1 : Matrix (Fin d) (Fin d) ℝ))
    (toEuclidean d) v hK
  rw [endpoint_euclidean,multivariateGaussian_zero_one] at h
  exact h

#print axioms endpoint_euclidean
#print axioms standardLaw

end
end KiwiLean.P5e.RestartD
