import KiwiLean.R404.Dec24ShapeCutoffMarkedVague
import KiwiLean.R404.TriangularRemoveVolumeCutoff

/-! K1613, §3: vague convergence in the volume variable for the *actual
untruncated* finite cluster, tested by any spatial polynomial in evaluations.
At a fixed compact volume window the spatial polynomial is uniformly bounded,
so deleting a distant disk costs only the ordinary finite-cluster tail. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction Topology

theorem marked_finite_box_error {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0)
    {B : ℝ} (bp : 0 ≤ B) (hφ : ∀ μ, shapeTestProd φ μ ≤ B*(μ.mass:ℝ)^m)
    (p : Set.Icc (0:ℝ) 1) {R : ℝ} (rp : 0<R) (K : ℝ) (f : ℝ →ᵇ ℝ)
    {U : ℝ} (up : 0≤U) (uc : ∀v>U, f v=0) :
    let g (ω : Config) := shapeTestProd φ (exactShapeEmpirical R ω)*f (scaledClusterVolume R ω)
    |R^armExponent*(∫ ω in finiteClusterEvent, g ω ∂siteLaw p) -
      R^armExponent*(∫ ω in euclideanNoArm R K, g ω ∂siteLaw p)| ≤
        (B*U^m*‖f‖)*R^armExponent*(siteLaw p).real (finiteEuclideanOuterArm R K) := by
  intro g
  let D := B*U^m*‖f‖
  have gp : Measurable g := (shapeTestProd_measurable_actual φ R).mul
    (f.continuous.measurable.comp (measurable_scaledClusterVolume R))
  have bnd (ω : Config) (hw : ω ∈ finiteClusterEvent) : ‖g ω‖ ≤ D := by
    have fin : (originCluster ω).Finite := Set.encard_ne_top_iff.mp hw
    have w0 := shapeTestProd_nonneg φ (exactShapeEmpirical R ω)
    have v0 := scaledClusterVolume_nonneg rp.le ω
    have ww := hφ (exactShapeEmpirical R ω)
    rw [empirical_mass_eq_scaled rp fin] at ww
    dsimp only [g]; rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg w0]
    by_cases hv : scaledClusterVolume R ω≤U
    · exact mul_le_mul (ww.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v0 hv m) bp))
        (f.norm_coe_le_norm _) (norm_nonneg _) (mul_nonneg bp (pow_nonneg up _))
    · rw [uc _ (lt_of_not_ge hv),norm_zero,mul_zero]
      exact mul_nonneg (mul_nonneg bp (pow_nonneg up _)) (norm_nonneg _)
  have int : IntegrableOn g finiteClusterEvent (siteLaw p) :=
    Integrable.of_bound gp.aestronglyMeasurable D
      ((ae_restrict_mem (μ:=siteLaw p) measurableSet_finiteClusterEvent).mono bnd)
  rw [←mul_sub,←setIntegral_sdiff (measurableSet_euclideanNoArm R K) int
    (euclideanNoArm_subset_finiteClusterEvent rp.le),abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _)]
  have he := norm_setIntegral_le_of_norm_le_const
      (μ:=siteLaw p) (s:=finiteEuclideanOuterArm R K) (f:=g) (C:=D) (by finiteness)
      (fun ω hw => bnd ω hw.1)
  rw [Real.norm_eq_abs] at he
  exact (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg rp.le _)).trans_eq (by dsimp only [D]; ring)

theorem true_marked_mass_vague_tests {σ : Type*} [Nonempty σ] {lam : ℝ}
    (P : σ → NearCriticalSpatialPath lam) {T : ℝ} (tail : SpatialFiniteTailBound P T)
    (good : ∀L:ℝ,∃K≥L,GoodSpatialCutoff P K)
    {m : ℕ} (φ : Fin m → (ℝ×ℝ) →ᵇ ℝ≥0) (f : ℝ →ᵇ ℝ) {δ U : ℝ}
    (dp : 0<δ) (lc : ∀v≤δ,f v=0) (up : 0≤U) (uc : ∀v>U,f v=0) :
    ∃ ℓ : ℝ, ∀ j, Tendsto (fun R : ℝ => R^armExponent *
      ∫ ω in finiteClusterEvent, shapeTestProd φ (exactShapeEmpirical R ω) *
        f (scaledClusterVolume R ω) ∂siteLaw ((P j).p R)) atTop (𝓝 ℓ) := by
  obtain ⟨B,hB,bnd⟩ := shapeTestProd_control φ
  let D := B*U^m*‖f‖
  have dn : 0≤D := mul_nonneg (mul_nonneg hB (pow_nonneg up _)) (norm_nonneg _)
  apply common_limit_of_approximation
  intro ε ep
  have ap : 0<armExponent := by norm_num [armExponent]
  have dec : Tendsto (fun K:ℝ => (D*T)*K^(-armExponent)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop ap).const_mul (D*T)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (dec.eventually (Iio_mem_nhds (half_pos ep)))
  obtain ⟨K,kp,hK⟩ := good (max 1 L)
  have k1 : 1≤K := (le_max_left _ _).trans kp
  have k0 := zero_lt_one.trans_le k1
  have sm : D*T*K^(-armExponent)<ε/2 := hL K ((le_max_right _ _).trans kp)
  obtain ⟨ℓ,hh⟩ := goodCutoff_marked_mass_vague_tests P hK φ f dp lc
  refine ⟨ℓ,fun j => ?_⟩
  have near := Metric.tendsto_nhds.mp (hh j) (ε/2) (half_pos ep)
  filter_upwards [eventually_gt_atTop (0:ℝ),tail j K k1,near] with R rp hr hn
  have err := marked_finite_box_error φ hB bnd ((P j).p R) rp K f up uc
  have b₁ : D*R^armExponent*(siteLaw ((P j).p R)).real (finiteEuclideanOuterArm R K) ≤ D*T*K^(-armExponent) :=
    (mul_le_mul_of_nonneg_left hr (mul_nonneg dn (Real.rpow_nonneg rp.le _))).trans_eq (by
      rw [Real.mul_rpow k0.le rp.le,Real.rpow_neg rp.le]
      field_simp [(Real.rpow_pos_of_pos rp armExponent).ne'])
  have e := err.trans (b₁.trans sm.le)
  rw [Real.dist_eq] at hn
  apply (abs_sub_le _ _ _).trans
  linarith only [e,hn]

#print axioms true_marked_mass_vague_tests
end KiwiLean.R404.Triangular
end
