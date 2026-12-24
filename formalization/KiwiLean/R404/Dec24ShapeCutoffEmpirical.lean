import KiwiLean.R404.Dec24ShapeEmpiricalPolynomial
import KiwiLean.R404.Dec24ShapeGoodCutoffTests

/-! K1613, §3: the continuous multipoint tests are the actual mixed
products of test integrals of the discrete finite empirical measure on
the event of no macroscopic arm, even if a test is not compactly
supported or several of its sampled sites coincide. -/
noncomputable section
open Set Filter MeasureTheory Function Finset
open scoped ENNReal NNReal Classical Real BigOperators Topology BoundedContinuousFunction
namespace KiwiLean.R404.Triangular

def shapeSpatialProduct {m : ℕ} (φ : Fin m → (ℝ × ℝ) →ᵇ ℝ≥0) : (Fin m → ℝ × ℝ) →ᵇ ℝ :=
  ∏ i, (BoundedContinuousFunction.comp ((↑) : ℝ≥0 → ℝ) NNReal.isometry_coe.lipschitzWith
    (φ i)).compContinuous ⟨fun y => y i,continuous_apply i⟩

@[simp] theorem shapeSpatialProduct_apply {m : ℕ} (φ : Fin m → (ℝ × ℝ) →ᵇ ℝ≥0) (y : Fin m → ℝ × ℝ) :
    shapeSpatialProduct φ y = ∏ i, (φ i (y i) : ℝ) := by
  simp [shapeSpatialProduct]

theorem areaPoint_eq_scaled_coordinates (R : ℝ) (x : Site) :
    RecordCross.areaPoint R x = R⁻¹ • latticeCoordinates x := by
  rw [RecordCross.areaPoint_coordinates]
  simp [latticeCoordinates,div_eq_inv_mul]

theorem noArm_test_sum {R : ℝ} (rp : 0 < R) (K : ℝ) (φ : (ℝ × ℝ) →ᵇ ℝ≥0)
    {ω : Config} (hw : ω ∈ euclideanNoArm R K) :
    ((exactShapeEmpirical R ω).testAgainstNN φ : ℝ) =
      R^(-volumeExponent) * ∑ z : latticeBox (euclideanCutoffBoxScale K*R),
        ({ξ | z.val ∈ originCluster ξ} : Set Config).indicator
          (fun _ => (φ (R⁻¹ • latticeCoordinates z.val) : ℝ)) ω := by
  let L := euclideanCutoffBoxScale K*R
  let C := originCluster_finite_on_euclideanNoArm rp.le hw
  have sub := originCluster_subset_cutoffBox rp.le hw
  let h (z : Site) := (φ (R⁻¹ • latticeCoordinates z):ℝ)
  rw [exactShapeEmpirical, RecordCross.areaClusterMeasure_eval, finiteShapeSites, dite_eq_left C]
  push_cast
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg rp.le _)]
  simp_rw [areaPoint_eq_scaled_coordinates]
  congr 1
  let F : Finset (latticeBox L) := Finset.univ.filter (fun z => z.val ∈ originCluster ω)
  have ih : (∑ z ∈ C.toFinset, h z) = ∑ z ∈ F, h z.val := by
    refine Finset.sum_bij (fun z hz => (⟨z,sub (C.mem_toFinset.mp hz)⟩ : latticeBox L)) ?_ ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.mem_toFinset.mp hz⟩
    · intro z _ z' _ he
      exact congrArg Subtype.val he
    · intro z hz
      exact ⟨z.val,C.mem_toFinset.mpr (Finset.mem_filter.mp hz).2,Subtype.ext rfl⟩
    · intro _ _; rfl
  change (∑ z ∈ C.toFinset,h z) = _
  rw [ih,show F = Finset.univ.filter (fun z : latticeBox L => z.val ∈ originCluster ω) from rfl,Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => by
    by_cases hz : z.val ∈ originCluster ω <;> simp [h,hz]

theorem noArm_empirical_product_eq {R : ℝ} (rp : 0 < R) (K : ℝ) {m : ℕ}
    (φ : Fin m → (ℝ × ℝ) →ᵇ ℝ≥0) {ω : Config} (hw : ω ∈ euclideanNoArm R K) :
    (∏ i, ((exactShapeEmpirical R ω).testAgainstNN (φ i) : ℝ)) =
      (R^(-volumeExponent))^m * ∑ x : Fin m → latticeBox (euclideanCutoffBoxScale K*R),
        (jointOrigin (fun i => (x i).val)).indicator
          (fun _ => shapeSpatialProduct φ (fun i => R⁻¹ • latticeCoordinates (x i).val)) ω := by
  simp_rw [noArm_test_sum rp K _ hw]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,Fintype.prod_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ω ∈ jointOrigin (fun i => (x i).val)
  · rw [indicator_of_mem hx,shapeSpatialProduct_apply]
    exact Finset.prod_congr rfl fun i _ => indicator_of_mem (show ω ∈ {ξ | (x i).val ∈ originCluster ξ} from hx i) _
  · rw [indicator_of_notMem hx]
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, (x i).val ∈ originCluster ω from hx)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem (show ω ∉ {ξ | (x i).val ∈ originCluster ξ} from hi) _)

#print axioms noArm_empirical_product_eq
end KiwiLean.R404.Triangular
