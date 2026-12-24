import KiwiLean.R404.Dec24ShapeClippedCenter
import KiwiLean.R404.Dec24ShapeExpectedCenteredLaw
/-! On a physical disk of radius k the axial coordinates are bounded by
2k; replacing the real barycenter by the continuous clipped one,
and bounding the observable to extend it to all finite measures,
leaves every mass-one cluster test unchanged there. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory Metric ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
theorem axial_mem_of_physical {x:ℝ×ℝ}{k:ℕ}(hx:‖shapePhysicalChart x‖≤(k:ℝ)):
    x∈closedBall (0:ℝ×ℝ) ((2*k:ℕ):ℝ):=by
  have w0:‖shapePhysicalChart x 0‖≤(k:ℝ):=(PiLp.norm_apply_le (shapePhysicalChart x) 0).trans hx
  have w1:‖shapePhysicalChart x 1‖≤(k:ℝ):=(PiLp.norm_apply_le (shapePhysicalChart x) 1).trans hx
  change |x.1+x.2/2|≤(k:ℝ) at w0
  change |Real.sqrt 3*x.2/2|≤(k:ℝ) at w1
  rw [abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (by norm_num:0<(2:ℝ))] at w1
  have root:1≤Real.sqrt 3:=by norm_num
  have y:|x.2|≤2*(k:ℝ):=by nlinarith only [w1,mul_le_mul_of_nonneg_right root (abs_nonneg x.2)]
  have z:|x.1|≤2*(k:ℝ):=by
    obtain ⟨a,b⟩:=abs_le.mp w0
    obtain ⟨c,d⟩:=abs_le.mp y
    apply abs_le.mpr;constructor <;> linarith
  rw [Metric.mem_closedBall,dist_zero_right]
  change max |x.1| |x.2| ≤ _
  push_cast;exact max_le z y
def clipScalar (M:ℝ)(hM:0≤M):BoundedContinuousFunction ℝ ℝ:=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x=>max (-M) (min x M))
    (continuous_const.max (continuous_id.min continuous_const)) M
    (fun x=>by rw [Real.norm_eq_abs];exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩)
def approximateTest (k:ℕ)(φ:BoundedContinuousFunction (ℝ×ℝ) ℝ)(μ:ShapeSpace):ℝ:=
  clipScalar ‖φ‖ (norm_nonneg _) (∫x,φ (x-clippedCenter (2*k) μ) ∂(μ:Measure (ℝ×ℝ)))
theorem continuous_approximateTest (k:ℕ){φ:BoundedContinuousFunction (ℝ×ℝ) ℝ}{L:ℝ≥0}(lip:LipschitzWith L φ):
    Continuous (approximateTest k φ):=
  (clipScalar _ _).continuous.comp (KiwiLean.R404.Shape.continuous_centered_integral lip _ (continuous_clippedCenter _))
theorem true_centered_eq {k:ℕ}{μ:ShapeSpace}(hg:μ∈shapeGood k)(φ:BoundedContinuousFunction (ℝ×ℝ) ℝ):
    centeredTest φ μ=approximateTest k φ μ:=by
  have s:μ (closedBall 0 ((2*k:ℕ):ℝ))ᶜ=0:=(FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    (ae_iff.mp (hg.2.mono fun _ hx=>axial_mem_of_physical hx))
  have b:=clippedCenter_eq hg.1 s
  have bound:=centeredTest_bound φ μ
  rw [Real.norm_eq_abs] at bound
  unfold approximateTest
  rw [b,←unitRead_eq hg.1]
  change centeredTest φ μ=max _ (min (centeredTest φ μ) _)
  rw [min_eq_left (abs_le.mp bound).2,max_eq_right (abs_le.mp bound).1]
#print axioms true_centered_eq
end KiwiLean.R404.Triangular.Shape
