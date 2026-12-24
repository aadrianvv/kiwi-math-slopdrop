import KiwiLean.R404.Dec24ShapeVolumeTestMoments

/-! K1613, §3: the literal finite marked measure on the mass half-line, from one
configuration, weighted by its own scaled mass and its true spatial moments. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction

def volumeCutoffMax (R K : ℝ) : ℝ :=
  ((latticeBox (euclideanCutoffBoxScale K*R)).ncard:ℝ)/R^volumeExponent

theorem noArm_scaled_le {R K : ℝ} (rp : 0 < R) {ω : Config} (hw : ω ∈ euclideanNoArm R K) :
    scaledClusterVolume R ω ≤ volumeCutoffMax R K := by
  change ((originCluster ω).ncard:ℝ)/R^volumeExponent ≤ _
  rw [originVolume_eq_truncated_on_euclideanNoArm rp.le hw]
  exact div_le_div_of_nonneg_right (truncatedVolume_le_boxCount _ _) (by positivity)

theorem integrable_cutoff_marked_pow (p : Set.Icc (0:ℝ) 1) {R : ℝ} (rp : 0 < R) (K : ℝ)
    {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0) (k : ℕ) :
    IntegrableOn (fun ω => shapeTestProd φ (exactShapeEmpirical R ω) * (scaledClusterVolume R ω)^k)
      (euclideanNoArm R K) (siteLaw p) := by
  obtain ⟨B,hB,bnd⟩ := shapeTestProd_control φ
  let D := volumeCutoffMax R K
  have dp : 0 ≤ D := by dsimp [D,volumeCutoffMax]; positivity
  apply (integrable_const (B*D^m * D^k)).mono'
    ((shapeTestProd_measurable_actual φ R).mul ((measurable_scaledClusterVolume R).pow_const k)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := siteLaw p) (measurableSet_euclideanNoArm R K)] with ω hw
  have v := scaledClusterVolume_nonneg rp.le ω
  have vb := noArm_scaled_le rp hw
  have g := bnd (exactShapeEmpirical R ω)
  rw [empirical_mass_eq_scaled rp (originCluster_finite_on_euclideanNoArm rp.le hw)] at g
  change ‖shapeTestProd φ (exactShapeEmpirical R ω) * (scaledClusterVolume R ω)^k‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (shapeTestProd_nonneg _ _) (pow_nonneg v _))]
  exact mul_le_mul (g.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v vb m) hB))
    (pow_le_pow_left₀ v vb k) (pow_nonneg v _) (mul_nonneg hB (pow_nonneg dp _))

def markedVolumeWeight {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0) (R : ℝ) (ω : Config) : ℝ :=
  shapeTestProd φ (exactShapeEmpirical R ω) * scaledClusterVolume R ω

theorem measurable_markedVolumeWeight {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0) (R : ℝ) :
    Measurable (markedVolumeWeight φ R) := (shapeTestProd_measurable_actual φ R).mul (measurable_scaledClusterVolume R)

def cutoffMarkedVolumeMeasure {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0)
    (p : Set.Icc (0:ℝ) 1) (R K : ℝ) : Measure ℝ :=
  ENNReal.ofReal (R^armExponent) • Measure.map (scaledClusterVolume R)
    (((siteLaw p).restrict (euclideanNoArm R K)).withDensity (fun ω => ENNReal.ofReal (markedVolumeWeight φ R ω)))

theorem finite_cutoffMarkedVolumeMeasure {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0) (p : Set.Icc (0:ℝ) 1)
    {R : ℝ} (rp : 0 < R) (K : ℝ) : IsFiniteMeasure (cutoffMarkedVolumeMeasure φ p R K) := by
  have int : IntegrableOn (markedVolumeWeight φ R) (euclideanNoArm R K) (siteLaw p) := by
    change IntegrableOn (fun ω => shapeTestProd φ (exactShapeEmpirical R ω) * scaledClusterVolume R ω) _ _
    simpa only [pow_one] using integrable_cutoff_marked_pow p rp K φ 1
  let : IsFiniteMeasure (((siteLaw p).restrict (euclideanNoArm R K)).withDensity
      (fun ω => ENNReal.ofReal (markedVolumeWeight φ R ω))) := isFiniteMeasure_withDensity_ofReal int.hasFiniteIntegral
  unfold cutoffMarkedVolumeMeasure
  refine ⟨?_⟩
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ univ)

def cutoffMarkedFiniteMeasure {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0)
    (p : Set.Icc (0:ℝ) 1) (R K : ℝ) : FiniteMeasure ℝ :=
  if rp : 0 < R then ⟨cutoffMarkedVolumeMeasure φ p R K,finite_cutoffMarkedVolumeMeasure φ p rp K⟩ else 0

theorem cutoffMarkedFinite_toMeasure {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0)
    (p : Set.Icc (0:ℝ) 1) {R : ℝ} (rp : 0 < R) (K : ℝ) :
    (cutoffMarkedFiniteMeasure φ p R K : Measure ℝ) = cutoffMarkedVolumeMeasure φ p R K := by
  have aux : cutoffMarkedFiniteMeasure φ p R K =
      (⟨cutoffMarkedVolumeMeasure φ p R K,finite_cutoffMarkedVolumeMeasure φ p rp K⟩ : FiniteMeasure ℝ) :=
    dite_eq_left rp
  rw [aux]; rfl

theorem integral_cutoffMarkedFinite {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0)
    (p : Set.Icc (0:ℝ) 1) {R : ℝ} (rp : 0 < R) (K : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ v, f v ∂(cutoffMarkedFiniteMeasure φ p R K : Measure ℝ)) = R^armExponent *
      ∫ ω in euclideanNoArm R K, markedVolumeWeight φ R ω * f (scaledClusterVolume R ω) ∂siteLaw p := by
  rw [cutoffMarkedFinite_toMeasure φ p rp K,cutoffMarkedVolumeMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg rp.le _),smul_eq_mul,
    integral_map (measurable_scaledClusterVolume R).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_markedVolumeWeight φ R).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  have hn (ω : Config) : 0 ≤ markedVolumeWeight φ R ω :=
    mul_nonneg (shapeTestProd_nonneg _ _) (scaledClusterVolume_nonneg rp.le _)
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

theorem integral_cutoffMarkedFinite_pow {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0)
    (p : Set.Icc (0:ℝ) 1) {R : ℝ} (rp : 0 < R) (K : ℝ) (k : ℕ) :
    (∫ v, v^k ∂(cutoffMarkedFiniteMeasure φ p R K : Measure ℝ)) = R^armExponent *
      ∫ ω in euclideanNoArm R K, shapeTestProd φ (exactShapeEmpirical R ω) *
        (scaledClusterVolume R ω)^(k+1) ∂siteLaw p := by
  rw [integral_cutoffMarkedFinite φ p rp K (·^k) (by fun_prop)]
  congr 1; apply integral_congr_ae; apply Eventually.of_forall; intro ω
  dsimp [markedVolumeWeight]; ring

theorem ae_cutoffMarkedFinite_support {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0)
    (p : Set.Icc (0:ℝ) 1) {R : ℝ} (rp : 0 < R) (K : ℝ) :
    ∀ᵐ v ∂(cutoffMarkedFiniteMeasure φ p R K : Measure ℝ), v ∈ Icc 0 (volumeCutoffMax R K) := by
  rw [cutoffMarkedFinite_toMeasure φ p rp K,cutoffMarkedVolumeMeasure]
  apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _)
  apply (ae_map_iff (measurable_scaledClusterVolume R).aemeasurable (p := fun v => v ∈ Icc 0 (volumeCutoffMax R K))
    measurableSet_Icc).mpr
  apply (ae_withDensity_iff (measurable_markedVolumeWeight φ R).ennreal_ofReal).mpr
  filter_upwards [ae_restrict_mem (μ := siteLaw p) (measurableSet_euclideanNoArm R K)] with ω hw _
  exact ⟨scaledClusterVolume_nonneg rp.le _,noArm_scaled_le rp hw⟩

#print axioms integral_cutoffMarkedFinite_pow
#print axioms ae_cutoffMarkedFinite_support
end KiwiLean.R404.Triangular
end
