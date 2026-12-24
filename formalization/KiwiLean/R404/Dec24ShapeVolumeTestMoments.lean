import KiwiLean.R404.Dec24ShapeActualCutoffMoments
import KiwiLean.R404.TriangularCutoffWeightedMeasures

/-! K1613, §3: insert any number of unit spatial tests to recover the
ordinary scaled-volume powers on the very same configuration. These are
the full moment inputs for the volume-weighted marked law, not just the
zeroth mixed spatial moment. -/
noncomputable section
open Set Filter MeasureTheory Function Finset
open scoped ENNReal NNReal Classical Real BigOperators Topology BoundedContinuousFunction
namespace KiwiLean.R404.Triangular

def shapeTestProd {m : ℕ} (φ : Fin m → (ℝ × ℝ) →ᵇ ℝ≥0) (μ : FiniteMeasure (ℝ × ℝ)) : ℝ :=
  ∏ i, (μ.testAgainstNN (φ i) : ℝ)

theorem shapeTestProd_nonneg {m : ℕ} (φ : Fin m → (ℝ × ℝ) →ᵇ ℝ≥0) (μ : FiniteMeasure (ℝ × ℝ)) :
    0 ≤ shapeTestProd φ μ := Finset.prod_nonneg fun _ _ => NNReal.coe_nonneg _

theorem shapeTestProd_control {m : ℕ} (φ : Fin m → (ℝ × ℝ) →ᵇ ℝ≥0) :
    ∃ B ≥ 0, ∀ μ : FiniteMeasure (ℝ × ℝ), shapeTestProd φ μ ≤ B*(μ.mass:ℝ)^m := by
  let g (i : Fin m) : (ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.comp ((↑) : ℝ≥0 → ℝ)
    NNReal.isometry_coe.lipschitzWith (φ i)
  refine ⟨∏ i, ‖g i‖,Finset.prod_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro μ
  have one (i : Fin m) : (μ.testAgainstNN (φ i) : ℝ) ≤ ‖g i‖*(μ.mass:ℝ) := by
    have leq (z : ℝ × ℝ) : φ i z ≤ Real.toNNReal ‖g i‖ := by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ (norm_nonneg _)]
      exact (le_abs_self ((φ i z):ℝ)).trans ((g i).norm_coe_le_norm z)
    have h := μ.testAgainstNN_mono (g := BoundedContinuousFunction.const _ (Real.toNNReal ‖g i‖)) leq
    rw [FiniteMeasure.testAgainstNN_const] at h
    simpa only [NNReal.coe_mul,Real.coe_toNNReal _ (norm_nonneg _)] using NNReal.coe_le_coe.mpr h
  exact (Finset.prod_le_prod₀ (fun _ _ => NNReal.coe_nonneg _) (fun i _ => one i)).trans_eq (by rw [Finset.prod_mul_distrib]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin])

theorem shapeTestProd_measurable_actual {m : ℕ} (φ : Fin m → (ℝ × ℝ) →ᵇ ℝ≥0) (R : ℝ) :
    Measurable (fun ω : Config => shapeTestProd φ (exactShapeEmpirical R ω)) := by
  let g (T : Finset Site) := shapeTestProd φ
    (RecordCross.areaClusterMeasure R (Real.toNNReal (R^(-volumeExponent))) T)
  intro s _
  have ge : (fun ω : Config => shapeTestProd φ (exactShapeEmpirical R ω)) ⁻¹' s =
      ⋃ F : {T : Finset Site // g T ∈ s}, {ω | finiteShapeSites ω = F.val} := by
    ext ω
    constructor
    · intro hw
      exact mem_iUnion.mpr ⟨⟨finiteShapeSites ω,hw⟩,rfl⟩
    · intro hw
      obtain ⟨F,hF⟩ := mem_iUnion.mp hw
      change g (finiteShapeSites ω) ∈ s
      rw [show finiteShapeSites ω = F.val from hF]
      exact F.property
  rw [ge]
  exact MeasurableSet.iUnion fun F => finiteShapeSites_fiber F.val

theorem empirical_mass_eq_scaled {R : ℝ} (rp : 0 < R) {ω : Config} (finite : (originCluster ω).Finite) :
    ((exactShapeEmpirical R ω).mass : ℝ) = scaledClusterVolume R ω := by
  rw [exactShapeEmpirical, RecordCross.areaClusterMeasure_mass, finiteShapeSites, dite_eq_left finite,
    NNReal.coe_mul,Real.coe_toNNReal _ (Real.rpow_nonneg rp.le _),NNReal.coe_natCast,
    ← Set.ncard_eq_toFinset_card (originCluster ω) finite,Real.rpow_neg rp.le,scaledClusterVolume,div_eq_inv_mul]
  rfl

theorem shapeTestProd_append_one {m k : ℕ} (φ : Fin m → (ℝ × ℝ) →ᵇ ℝ≥0) (μ : FiniteMeasure (ℝ × ℝ)) :
    shapeTestProd (Fin.append φ (fun _ : Fin k => (1:(ℝ × ℝ) →ᵇ ℝ≥0))) μ =
      shapeTestProd φ μ * (μ.mass:ℝ)^k := by
  unfold shapeTestProd
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,FiniteMeasure.testAgainstNN_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem goodCutoff_spatial_volume_moments {σ : Type*} [Nonempty σ] {lam K : ℝ}
    (P : σ → NearCriticalSpatialPath lam) (good : GoodSpatialCutoff P K)
    {m : ℕ} (φ : Fin m → (ℝ × ℝ) →ᵇ ℝ≥0) (k : ℕ) :
    ∃ a : ℝ, ∀ j, Tendsto (fun R : ℝ => R^armExponent *
      (∫ ω in euclideanNoArm R K, shapeTestProd φ (exactShapeEmpirical R ω) *
        (scaledClusterVolume R ω)^(k+1) ∂siteLaw ((P j).p R))) atTop (𝓝 a) := by
  let ψ := Fin.append φ (fun _ : Fin (k+1) => (1:(ℝ×ℝ) →ᵇ ℝ≥0))
  obtain ⟨f,h⟩ := goodCutoff_actual_empirical_moments P good (m:=m+(k+1)) (by omega)
  refine ⟨_,fun j => (h ψ j).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  congr 1
  apply setIntegral_congr_fun (measurableSet_euclideanNoArm _ _)
  intro ω hω
  exact (shapeTestProd_append_one (k:=k+1) φ (exactShapeEmpirical R ω)).trans (by
    rw [empirical_mass_eq_scaled rp (originCluster_finite_on_euclideanNoArm rp.le hω)])

#print axioms shapeTestProd_control
#print axioms goodCutoff_spatial_volume_moments
end KiwiLean.R404.Triangular
