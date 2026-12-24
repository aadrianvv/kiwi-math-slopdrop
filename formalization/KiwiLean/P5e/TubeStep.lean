import KiwiLean.P5e.TubeMass
import KiwiLean.P5e.PlanarRotation
import KiwiLean.P5e.PathSize

/-! A short steering cell: small endpoint error and a uniform
supremum cap. No Brownian bridge conditioning is required. -/
namespace KiwiLean.P5e.Tube
open MeasureTheory ProbabilityTheory Real KiwiLean.P5d Pieces
noncomputable section

def steer (x : Plane) (r K : ℝ) : Set (WalkPath 2) :=
  {w | ‖axes (w 1)-x‖ ≤ r ∧ ∀ t, ‖axes (w t)‖ ≤ K}

theorem steer_meas (x : Plane) (r K : ℝ) : MeasurableSet (steer x r K) := by
  have he (t : ↥unitInterval) : Continuous (fun w : WalkPath 2 ↦ axes (w t)) :=
    axes.continuous.comp (continuous_eval_const t)
  have hc : IsClosed {w : WalkPath 2 | ∀ t, ‖axes (w t)‖ ≤ K} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t ↦ isClosed_le (he t).norm continuous_const
  exact ((isClosed_le ((he 1).sub continuous_const).norm continuous_const).inter hc).measurableSet

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure (WalkPath 2)}
    (H : BrownianMesh X μ B)
    (h : (B : Measure (WalkPath 2)).map (endpoint axes) = planar 1)
include H h

theorem steer_bound {x : Plane} {L r : ℝ} (hx : ‖x‖ ≤ L)
    (hr : 0 < r) (hu : r ≤ 1) (K : ℝ) :
    (floorPDF L*r)^2 - 4*(exp 1 * exp (-K)) ≤
      (B : Measure (WalkPath 2)).real (steer x r K) := by
  let ν := (B : Measure (WalkPath 2))
  let S := {y : Plane | ‖y-x‖ ≤ r}
  let U := {w : WalkPath 2 | ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ K < ‖project axes w t‖}
  have hs : MeasurableSet S :=
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hi : endpoint axes ⁻¹' S ⊆ steer x r K ∪ U := by
    intro w hw
    refine or_iff_not_imp_right.mpr (fun hh ↦ ⟨hw,fun t ↦ le_of_not_gt fun he ↦ ?_⟩)
    exact hh ⟨(t:ℝ),t.property.1,t.property.2,by rw [point_eq]; exact he⟩
  have he : ν.real (endpoint axes ⁻¹' S) = (planar 1).real S := by
    rw [← h,measureReal_def,measureReal_def,Measure.map_apply (endpoint_meas axes) hs]
  have hh : (floorPDF L*r)^2 ≤ ν.real (endpoint axes ⁻¹' S) :=
    (square_mass hx hr hu).trans_eq he.symm
  exact sub_le_iff_le_add.mpr (hh.trans ((measureReal_mono hi (measure_ne_top ν _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl
      (norm_escape (projected_law axes H h) K)))))

#print axioms steer_bound
end
end KiwiLean.P5e.Tube