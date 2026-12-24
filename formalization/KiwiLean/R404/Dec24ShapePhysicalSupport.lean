import KiwiLean.R404.Dec24ShapeEmpiricalLaw
import KiwiLean.R404.Dec23EuclideanMaxRadius

/-! K1613, §5. Literal physical coordinates and the radius bound on
the support of the actual empirical counting measure. The triangle
lattice's axial maximum radius is not the physical Euclidean norm. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set MeasureTheory Filter
open scoped ENNReal NNReal Classical

def shapePhysicalChart (u : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u.1+u.2/2, Real.sqrt 3*u.2/2]

theorem continuous_shapePhysicalChart : Continuous shapePhysicalChart := by
  unfold shapePhysicalChart
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> fun_prop

theorem injective_shapePhysicalChart : Function.Injective shapePhysicalChart := by
  intro x y he
  have hy : x.2=y.2 := by
    have H := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) he
    change Real.sqrt 3*x.2/2=Real.sqrt 3*y.2/2 at H
    exact (mul_left_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3))) (by linarith)
  have hx : x.1=y.1 := by
    have H := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) he
    change x.1+x.2/2=y.1+y.2/2 at H
    linarith
  exact Prod.ext hx hy

theorem shapePhysicalChart_areaPoint (R : ℝ) (x : Site) :
    shapePhysicalChart (RecordCross.areaPoint R x)=R⁻¹ • equilateral x := by
  rw [RecordCross.areaPoint_coordinates]
  ext i
  fin_cases i <;> simp [shapePhysicalChart,equilateral,div_eq_mul_inv] <;> ring

theorem shapePhysicalChart_mem_ball {R K : ℝ} (hR : 0<R) (hK : 0≤K)
    {ω : Config} (hρ : clusterRadius ω≤ENNReal.ofReal (K*R)) {x : Site}
    (hx : x∈originCluster ω) :
    ‖shapePhysicalChart (RecordCross.areaPoint R x)‖≤2*K := by
  have hp := (siteRadius_le_clusterRadius hx).trans hρ
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_ofReal (mul_nonneg hK hR.le)] at h
  have hsite : (siteRadius x : ℝ)≤K*R := by exact_mod_cast h
  rw [shapePhysicalChart_areaPoint,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
  change R⁻¹*euclideanRadius x≤2*K
  rw [←div_eq_inv_mul]
  apply (div_le_iff₀ hR).mpr
  linarith [euclideanRadius_le_two_siteRadius x]

theorem finiteShapeSites_subset_cluster {ω : Config} {x : Site} (hx : x∈finiteShapeSites ω) :
    x∈originCluster ω := by
  by_cases h : (originCluster ω).Finite
  · simpa [finiteShapeSites,h] using hx
  · simp [finiteShapeSites,h] at hx

theorem exactShapeEmpirical_ae_physical_ball {R K : ℝ} (hR : 0<R) (hK : 0≤K)
    {ω : Config} (hρ : clusterRadius ω≤ENNReal.ofReal (K*R)) :
    ∀ᵐ u ∂(exactShapeEmpirical R ω : Measure (ℝ×ℝ)), ‖shapePhysicalChart u‖≤2*K := by
  let E := {u : ℝ×ℝ | ¬ (‖shapePhysicalChart u‖≤2*K)}
  have mE : MeasurableSet E := ((isClosed_le continuous_shapePhysicalChart.norm continuous_const).measurableSet).compl
  change (exactShapeEmpirical R ω : Measure (ℝ×ℝ)) E=0
  rw [exactShapeEmpirical, RecordCross.areaClusterMeasure, FiniteMeasure.toMeasure_smul,
    FiniteMeasure.toMeasure_sum, Measure.smul_apply]
  simp only [Measure.coe_finsetSum, Finset.sum_apply]
  have hzero : (∑ x ∈ finiteShapeSites ω, ((RecordCross.areaSingleSite (RecordCross.areaPoint R x) : FiniteMeasure (ℝ×ℝ)) : Measure (ℝ×ℝ)) E)=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    change Measure.dirac (RecordCross.areaPoint R x) E=0
    rw [Measure.dirac_apply' _ mE]
    exact indicator_of_notMem (by exact not_not_intro (shapePhysicalChart_mem_ball hR hK hρ (finiteShapeSites_subset_cluster hx))) _
  rw [hzero,smul_zero]

#print axioms exactShapeEmpirical_ae_physical_ball
#print axioms injective_shapePhysicalChart
end KiwiLean.R404.Triangular
end
