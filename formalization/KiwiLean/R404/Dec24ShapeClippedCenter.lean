import KiwiLean.R404.Dec24ShapeWeakReadKernel
import KiwiLean.R404.Dec24ShapeCenteredTest
/-! A weakly continuous pointwise cutoff of the actual barycenter.
On a mass-one axial disk this is exactly the coordinate mean, not a
surrogate location. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory Metric ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
def clippedCoordinate (f:(ℝ×ℝ)→ℝ)(c:Continuous f)(k:ℕ):BoundedContinuousFunction (ℝ×ℝ) ℝ:=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x=>max (-(k:ℝ)) (min (f x) (k:ℝ)))
    (continuous_const.max (c.min continuous_const)) k (fun x=>by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_max_left _ _,max_le (by have h:0≤(k:ℝ):=Nat.cast_nonneg _;linarith) (min_le_right _ _)⟩)
def clippedCenter (k:ℕ)(μ:ShapeSpace):ℝ×ℝ :=
  (∫ x,clippedCoordinate Prod.fst continuous_fst k x ∂(μ:Measure (ℝ×ℝ)),
   ∫ x,clippedCoordinate Prod.snd continuous_snd k x ∂(μ:Measure (ℝ×ℝ)))
theorem continuous_clippedCenter (k:ℕ):Continuous (clippedCenter k):=
  (FiniteMeasure.continuous_integral_boundedContinuousFunction _).prodMk
    (FiniteMeasure.continuous_integral_boundedContinuousFunction _)
theorem clippedCenter_eq {μ:ShapeSpace}{k:ℕ}(unit:μ.mass=1)
    (support:μ (closedBall 0 (k:ℝ))ᶜ=0):clippedCenter k μ=barycenter μ:=by
  have ae:∀ᵐ x ∂(μ:Measure (ℝ×ℝ)), x∈closedBall (0:ℝ×ℝ) (k:ℝ):=ae_iff.mpr ((FiniteMeasure.null_iff_toMeasure_null _ _).mp support)
  have both (x:ℝ×ℝ)(hx:x∈closedBall (0:ℝ×ℝ) (k:ℝ)): |x.1|≤k ∧ |x.2|≤k:=by
    have hn:‖x‖≤(k:ℝ):=by simpa [Metric.mem_closedBall] using hx
    exact ⟨(norm_fst_le x).trans hn,(norm_snd_le x).trans hn⟩
  unfold clippedCenter barycenter
  rw [unitRead_eq unit]
  apply Prod.ext
  · apply integral_congr_ae
    filter_upwards [ae] with x hx
    obtain ⟨lo,hi⟩:=abs_le.mp (both x hx).1
    change max _ (min _ _)=_
    rw [min_eq_left hi,max_eq_right lo]
  · apply integral_congr_ae
    filter_upwards [ae] with x hx
    obtain ⟨lo,hi⟩:=abs_le.mp (both x hx).2
    change max _ (min _ _)=_
    rw [min_eq_left hi,max_eq_right lo]
#print axioms clippedCenter_eq
end KiwiLean.R404.Triangular.Shape
