import KiwiLean.P5e.PlaneProjection
import KiwiLean.P5e.ShortExtension
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Rotating by π/4 changes coordinatewise ordering to ordering on a
short graph. The product normal law is invariant by Fernique's rotation
lemma, so the endpoint hypothesis is unchanged. -/
namespace KiwiLean.P5e.Pieces
open MeasureTheory ProbabilityTheory KiwiLean.P5d Real Spatial
noncomputable section

def axes : VectorD 2 →L[ℝ] Plane :=
  (ContinuousLinearMap.proj (0 : Fin 2) : VectorD 2 →L[ℝ] ℝ).prod
    (ContinuousLinearMap.proj (1 : Fin 2))

def rotated : VectorD 2 →L[ℝ] Plane :=
  (ContinuousLinearMap.rotation (π/4)).comp axes

theorem rotated_law {B : ProbabilityMeasure (WalkPath 2)}
    (h : (B : Measure (WalkPath 2)).map (endpoint axes) = planar 1) :
    (B : Measure (WalkPath 2)).map (endpoint rotated) = planar 1 := by
  let G : Plane →L[ℝ] Plane := ContinuousLinearMap.rotation (π/4)
  change (B : Measure (WalkPath 2)).map (G ∘ endpoint axes) = _
  rw [← Measure.map_map G.continuous.measurable (endpoint_meas axes),h]
  have hz : (∫ x, id x ∂gaussianReal 0 (1:ℝ).toNNReal) = 0 := integral_id_gaussianReal
  exact IsGaussian.map_rotation_eq_self hz (π/4)

theorem rotated_le {x y : VectorD 2} (h : x ≤ y) :
    |(rotated x).2-(rotated y).2| ≤ (rotated y).1-(rotated x).1 := by
  let C := √2/2
  have hc : 0 ≤ C := by unfold C; positivity
  have he (v : VectorD 2) : rotated v = (C*v 0+C*v 1,-C*v 0+C*v 1) := by
    rw [rotated,ContinuousLinearMap.comp_apply,ContinuousLinearMap.rotation_apply,
      cos_pi_div_four,sin_pi_div_four]
    rfl
  rw [he x,he y,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left (h 0) hc,
    mul_le_mul_of_nonneg_left (h 1) hc]

theorem rotated_short {w : WalkPath 2} {E : Set ↥unitInterval} (h : MonotoneOn w E) :
    MonotoneOn (fun t ↦ (rotated (w t)).1) E ∧
      ∃ f : ℝ → ℝ, Short f ∧ ∀ t ∈ E, (rotated (w t)).2 = f (rotated (w t)).1 := by
  constructor
  · intro s hs t ht hst
    exact sub_nonneg.mp ((abs_nonneg _).trans (rotated_le (h hs ht hst)))
  refine short_extension (X := fun t ↦ (rotated (w t)).1)
    (Y := fun t ↦ (rotated (w t)).2) ?_
  intro s hs t ht
  rcases le_total s t with hst | hst
  · rw [abs_sub_comm (rotated (w s)).1]
    exact (rotated_le (h hs ht hst)).trans (le_abs_self _)
  · rw [abs_sub_comm (rotated (w s)).2]
    exact (rotated_le (h ht hs hst)).trans (le_abs_self _)

#print axioms rotated_law
#print axioms rotated_short
end
end KiwiLean.P5e.Pieces