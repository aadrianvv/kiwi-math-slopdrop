import KiwiLean.R404.Dec24ShapeLawCompactness

/-! K1613, §3: the literal exact-mass weak law is concentrated on its
actual deterministic mass, and the axial cluster radius controls the
compact finite-measure support event used by the nested Prokhorov proof. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology Classical
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem exactShapeWeakLaw_mass (p : Set.Icc (0:ℝ) 1) (n : ℕ) (R : ℝ)
    (pos : 0<fullVolumeMass p n) :
    ∀ᵐ μ ∂(exactShapeWeakLaw p n R pos : Measure (FiniteMeasure (ℝ×ℝ))),
      μ.mass=Real.toNNReal (R^(-volumeExponent))*(n:ℝ≥0) := by
  change ∀ᵐ μ ∂Measure.map (exactShapeEmpirical R) (exactShapeSource p n pos : Measure Config), _
  apply (ae_map_iff (measurable_exactShapeWeakEmpirical R).aemeasurable
    (measurableSet_eq_fun FiniteMeasure.continuous_mass.measurable measurable_const)).mpr
  exact ae_cond_of_forall_mem ((measurableSet_singleton (n:ℕ∞)).preimage measurable_clusterVolume)
    (fun ω hw => exactShapeEmpirical_mass hw R)

theorem exactShapeEmpirical_axial_support {R K : ℝ} (hR : 0<R) (hK : 0≤K)
    {ω : Config} (hρ : clusterRadius ω≤ENNReal.ofReal (K*R)) :
    (exactShapeEmpirical R ω : Measure (ℝ×ℝ)) (closedBall 0 K)ᶜ=0 := by
  let E := (closedBall (0:ℝ×ℝ) K)ᶜ
  have mE : MeasurableSet E := isClosed_closedBall.measurableSet.compl
  have mem (x : Site) (hx : x∈finiteShapeSites ω) : RecordCross.areaPoint R x∈closedBall (0:ℝ×ℝ) K := by
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((siteRadius_le_clusterRadius (finiteShapeSites_subset_cluster hx)).trans hρ)
    rw [ENNReal.toReal_ofReal (mul_nonneg hK hR.le)] at H
    have hsite : (siteRadius x:ℝ)≤K*R := by exact_mod_cast H
    have z : RecordCross.areaPoint R 0=0 := by rw [RecordCross.areaPoint_coordinates]; simp
    change dist (RecordCross.areaPoint R x) 0≤K
    rw [dist_comm,←z,RecordCross.areaPoint_dist hR]
    simpa [latticeDist] using (div_le_iff₀ hR).mpr hsite
  change (exactShapeEmpirical R ω : Measure (ℝ×ℝ)) E=0
  rw [exactShapeEmpirical,RecordCross.areaClusterMeasure,FiniteMeasure.toMeasure_smul,
    FiniteMeasure.toMeasure_sum,Measure.smul_apply]
  simp only [Measure.coe_finsetSum,Finset.sum_apply]
  have z : (∑ x ∈ finiteShapeSites ω, ((RecordCross.areaSingleSite (RecordCross.areaPoint R x):FiniteMeasure (ℝ×ℝ)) : Measure (ℝ×ℝ)) E)=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    change Measure.dirac (RecordCross.areaPoint R x) E=0
    rw [Measure.dirac_apply' _ mE]
    exact indicator_of_notMem (by exact not_not_intro (mem x hx)) _
  rw [z,smul_zero]

theorem exactShapeEmpirical_mem_shapeCompact {R : ℝ} (hR : 0<R) {ω : Config}
    {n k : ℕ} (hω : clusterVolume ω=(n:ℕ∞)) {C : ℝ≥0}
    (mass : Real.toNNReal (R^(-volumeExponent))*(n:ℝ≥0)≤C)
    (hρ : clusterRadius ω≤ENNReal.ofReal ((k:ℝ)*R)) : exactShapeEmpirical R ω∈shapeCompact C k := by
  refine ⟨?_,?_⟩
  · rwa [exactShapeEmpirical_mass hω]
  · exact (FiniteMeasure.null_iff_toMeasure_null _ _).mpr (exactShapeEmpirical_axial_support hR (Nat.cast_nonneg k) hρ)

theorem exactShapeWeakLaw_bad_compact_le_radius (p : Set.Icc (0:ℝ) 1) (n : ℕ) {R : ℝ}
    (hR : 0<R) (pos : 0<fullVolumeMass p n) (k : ℕ) {C : ℝ≥0}
    (mass : Real.toNNReal (R^(-volumeExponent))*(n:ℝ≥0)≤C) :
    (exactShapeWeakLaw p n R pos : Measure (FiniteMeasure (ℝ×ℝ))) (shapeCompact C k)ᶜ≤
      (exactShapeSource p n pos : Measure Config) {ω | ENNReal.ofReal ((k:ℝ)*R)≤clusterRadius ω} := by
  change (Measure.map (exactShapeEmpirical R) (exactShapeSource p n pos : Measure Config)) _≤_
  rw [Measure.map_apply (measurable_exactShapeWeakEmpirical _) (isCompact_shapeCompact C k).isClosed.measurableSet.compl]
  apply measure_mono_ae
  change ∀ᵐ ω ∂(exactShapeSource p n pos : Measure Config), _
  have hmass : ∀ᵐ ω ∂(exactShapeSource p n pos : Measure Config), clusterVolume ω=(n:ℕ∞) :=
    ae_cond_of_forall_mem ((measurableSet_singleton (n:ℕ∞)).preimage measurable_clusterVolume) (fun _ hx => hx)
  filter_upwards [hmass] with ω hw hbad
  by_contra h
  exact hbad (exactShapeEmpirical_mem_shapeCompact hR hw mass (lt_of_not_ge h).le)

#print axioms exactShapeWeakLaw_bad_compact_le_radius
#print axioms exactShapeWeakLaw_mass
end KiwiLean.R404.Triangular
end
