import KiwiLean.R404.TriangularCutoffVagueLimit

/-! R404 §4: removing the cutoff counts only finite clusters.
The approximation error is bounded by the actual finite outer-arm
event of (8), and can be made small at arbitrarily large good K. -/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Classical Real BigOperators Topology

namespace KiwiLean.R404.Triangular

def finiteClusterEvent : Set Config := {ω | clusterVolume ω ≠ ⊤}

theorem measurableSet_finiteClusterEvent : MeasurableSet finiteClusterEvent :=
  ((measurableSet_singleton (⊤:ℕ∞)).preimage measurable_clusterVolume).compl

def finiteEuclideanOuterArm (R K : ℝ) : Set Config :=
  finiteClusterEvent \ euclideanNoArm R K

theorem finiteEuclideanOuterArm_eq (R K : ℝ) :
    finiteEuclideanOuterArm R K = {ω | EuclideanArm (K*R) ω ∧ clusterVolume ω ≠ ⊤} := by
  ext ω
  simp [finiteEuclideanOuterArm,finiteClusterEvent,euclideanNoArm,and_comm]

def finiteClusterVolumeMeasure (p : Set.Icc (0:ℝ) 1) (R : ℝ) : Measure ℝ :=
  ENNReal.ofReal (R^armExponent) •
    Measure.map (scaledClusterVolume R) ((siteLaw p).restrict finiteClusterEvent)

theorem euclideanNoArm_subset_finiteClusterEvent {R K : ℝ} (hR : 0 ≤ R) :
    euclideanNoArm R K ⊆ finiteClusterEvent := by
  intro ω hω
  exact Set.encard_ne_top_iff.mpr (originCluster_finite_on_euclideanNoArm hR hω)

theorem finite_cutoff_test_error_le (p : Set.Icc (0:ℝ) 1) {R K : ℝ} (hR : 0 < R)
    (f : BoundedContinuousFunction ℝ ℝ) :
    |(∫ v, f v ∂finiteClusterVolumeMeasure p R)-(∫ v, f v ∂cutoffVolumeMeasure p R K)| ≤
      ‖f‖*R^armExponent*(siteLaw p).real (finiteEuclideanOuterArm R K) := by
  let g (ω : Config) := f (scaledClusterVolume R ω)
  have hgMeas : Measurable g := f.continuous.measurable.comp (measurable_scaledClusterVolume R)
  have hg : Integrable g (siteLaw p) :=
    (integrable_const ‖f‖).mono' hgMeas.aestronglyMeasurable
      (Eventually.of_forall fun ω => f.norm_coe_le_norm (scaledClusterVolume R ω))
  rw [finiteClusterVolumeMeasure,cutoffVolumeMeasure,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _),smul_eq_mul,smul_eq_mul,
    integral_map (measurable_scaledClusterVolume R).aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map (measurable_scaledClusterVolume R).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  change |R^armExponent*(∫ ω in finiteClusterEvent, g ω ∂siteLaw p) -
    R^armExponent*(∫ ω in euclideanNoArm R K, g ω ∂siteLaw p)| ≤ _
  rw [← mul_sub,← setIntegral_sdiff (measurableSet_euclideanNoArm R K) hg.integrableOn
    (euclideanNoArm_subset_finiteClusterEvent hR.le),abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hR.le _)]
  have H := norm_setIntegral_le_of_norm_le_const
    (μ := siteLaw p) (s := finiteEuclideanOuterArm R K) (f := g) (C := ‖f‖) (by finiteness)
    (fun ω _ => f.norm_coe_le_norm (scaledClusterVolume R ω))
  rw [Real.norm_eq_abs] at H
  exact (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hR.le _)).trans_eq (by ring)

/-- The explicit finite-tail input used to remove good cutoffs in
§4. Infinite clusters are never counted in this bound. -/
def SpatialFiniteTailBound {σ : Type*} {lam : ℝ} (P : σ → NearCriticalSpatialPath lam)
    (B : ℝ) : Prop :=
  ∀ j K, 1 ≤ K → ∀ᶠ R : ℝ in atTop,
    (siteLaw ((P j).p R)).real (finiteEuclideanOuterArm R K) ≤ B*(K*R)^(-armExponent)

def GoodSpatialCutoff {σ : Type*} {lam : ℝ} (P : σ → NearCriticalSpatialPath lam) (K : ℝ) : Prop :=
  ∃ A ≥ 0,
    (∀ j, ∀ᶠ R : ℝ in atTop,
      ∀ L : ℕ, 0 < L → (L:ℝ) ≤ (euclideanCutoffBoxScale K*R)/2 →
        (siteLaw ((P j).p R)).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ A*(L:ℝ)^(-armExponent)) ∧
    (∀ (m : ℕ), 0 < m → ∀ y : Fin m → ℝ×ℝ,
      spatialInterior K y → SpatialEq6Inputs P K y)

theorem finiteClusterVolume_test_common_limit {σ : Type*} [Nonempty σ] {lam : ℝ}
    (P : σ → NearCriticalSpatialPath lam) {B : ℝ} (hTail : SpatialFiniteTailBound P B)
    (hGood : ∀ L : ℝ, ∃ K ≥ L, GoodSpatialCutoff P K)
    (f : BoundedContinuousFunction ℝ ℝ) {δ : ℝ} (hδ : 0 < δ) (hf : ∀ x ≤ δ, f x = 0) :
    ∃ ℓ : ℝ, ∀ j,
      Tendsto (fun R : ℝ => ∫ v, f v ∂finiteClusterVolumeMeasure ((P j).p R) R) atTop (𝓝 ℓ) := by
  apply common_limit_of_approximation
  intro ε hε
  have ha : 0 < armExponent := by norm_num [armExponent]
  have hDecay : Tendsto (fun K : ℝ => (‖f‖*B)*K^(-armExponent)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop ha).const_mul (‖f‖*B)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hDecay.eventually (Iio_mem_nhds (half_pos hε)))
  obtain ⟨K,hK, A,hA,hArm,hJoint⟩ := hGood (max 1 L)
  have hK₁ : 1 ≤ K := (le_max_left _ _).trans hK
  have hKp : 0 < K := by linarith only [hK₁]
  have hCutSmall : ‖f‖*B*K^(-armExponent) < ε/2 := hL K ((le_max_right _ _).trans hK)
  obtain ⟨ν,hν,hVague⟩ := nearCritical_cutoffVolume_vague P hA hArm hJoint
  refine ⟨∫ v, f v ∂removeVolumeWeight ν,?_⟩
  intro j
  have hC := Metric.tendsto_nhds.mp (hVague j f δ hδ hf) (ε/2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (0:ℝ),hTail j K hK₁,hC] with R hR hOuter hNear
  have hOrigin := finite_cutoff_test_error_le ((P j).p R) hR f (K := K)
  have h₀ : ‖f‖*R^armExponent*(siteLaw ((P j).p R)).real (finiteEuclideanOuterArm R K) ≤
      ‖f‖*B*K^(-armExponent) :=
    (mul_le_mul_of_nonneg_left hOuter (by positivity)).trans_eq (by
      rw [Real.mul_rpow hKp.le hR.le,Real.rpow_neg hR.le]
      field_simp [(Real.rpow_pos_of_pos hR armExponent).ne'])
  have hT := hOrigin.trans (h₀.trans hCutSmall.le)
  rw [Real.dist_eq] at hNear
  have Δ := abs_sub_le (∫ v, f v ∂finiteClusterVolumeMeasure ((P j).p R) R)
    (∫ v, f v ∂cutoffVolumeMeasure ((P j).p R) R K) (∫ v, f v ∂removeVolumeWeight ν)
  exact Δ.trans (by linarith only [hT,hNear])

#print axioms finite_cutoff_test_error_le
#print axioms finiteClusterVolume_test_common_limit

end KiwiLean.R404.Triangular

