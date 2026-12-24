import KiwiLean.R404.Dec24ShapeExpectedCenteredLaw
import KiwiLean.R404.Dec24ShapeProbabilityNormalize
/-! Remove all continuum notation on the finite side. Given V=n, the
kernel selects an actual site uniformly, and centers at the arithmetic
mean of this very same cluster. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology BigOperators Classical
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
theorem literal_site_average {n:ℕ}(hn:0<n)(ω:Config)(f:(ℝ×ℝ)→ℝ):
    (∫x,f x ∂(exactShapeEmpirical (shapeNaturalScale n) ω:Measure (ℝ×ℝ))) =
      (n:ℝ)⁻¹*∑t∈finiteShapeSites ω,f (RecordCross.areaPoint (shapeNaturalScale n) t):=by
  let R:=shapeNaturalScale n
  let a:=Real.toNNReal (R^(-volumeExponent))
  rw [exactShapeEmpirical, RecordCross.areaClusterMeasure,FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_sum]
  change (∫x,f x ∂((a:ℝ≥0∞) • (∑t∈finiteShapeSites ω,Measure.dirac (RecordCross.areaPoint R t))))=_
  rw [integral_smul_measure,integral_finsetSum_measure (fun _ _=>integrable_dirac (by simp))]
  simp only [integral_dirac,smul_eq_mul,ENNReal.coe_toReal]
  congr 1
  dsimp [a,R]
  rw [shapeNaturalScale_density hn]
  exact max_eq_left (inv_nonneg.mpr (Nat.cast_nonneg _))
def siteAveragePosition (n:ℕ)(ω:Config):ℝ×ℝ :=
  ((n:ℝ)⁻¹*∑t∈finiteShapeSites ω,(RecordCross.areaPoint (shapeNaturalScale n) t).1,
   (n:ℝ)⁻¹*∑t∈finiteShapeSites ω,(RecordCross.areaPoint (shapeNaturalScale n) t).2)
theorem barycenter_eq_site_mean {n:ℕ}(hn:0<n){ω:Config}(h:clusterVolume ω=(n:ℕ∞)):
    barycenter (exactShapeEmpirical (shapeNaturalScale n) ω)=siteAveragePosition n ω:=by
  unfold barycenter
  rw [unitRead_eq (shapeNaturalScale_mass hn h)]
  exact Prod.ext (literal_site_average hn ω Prod.fst) (literal_site_average hn ω Prod.snd)
theorem centered_empirical_is_site_average {n:ℕ}(hn:0<n){ω:Config}(h:clusterVolume ω=(n:ℕ∞))
    (φ:BoundedContinuousFunction (ℝ×ℝ) ℝ):
    centeredTest φ (exactShapeEmpirical (shapeNaturalScale n) ω)=
      (n:ℝ)⁻¹*∑t∈finiteShapeSites ω,φ (RecordCross.areaPoint (shapeNaturalScale n) t-siteAveragePosition n ω):=by
  unfold centeredTest
  rw [unitRead_eq (shapeNaturalScale_mass hn h),barycenter_eq_site_mean hn h]
  exact literal_site_average hn ω _
#print axioms centered_empirical_is_site_average
end KiwiLean.R404.Triangular.Shape
