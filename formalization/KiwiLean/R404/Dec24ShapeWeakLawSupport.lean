import KiwiLean.R404.Dec24ShapeGyrationObservable
import KiwiLean.R404.Dec24ShapeProbabilityNormalize
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! K1613, the actual shape law on the weak Borel space. The empirical
map is unchanged and remains measurable because it has countable range.
The good support sets are closed by a continuous bounded defect integral. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical

attribute [local instance] shapeWeakMeasurable shapeWeakBorel

theorem measurable_exactShapeWeakEmpirical (R : ℝ) : Measurable (exactShapeEmpirical R) := by
  let f := RecordCross.areaClusterMeasure R (Real.toNNReal (R ^ (-volumeExponent)))
  intro s _
  have E : exactShapeEmpirical R ⁻¹' s =
      ⋃ F : {T : Finset Site // f T ∈ s}, {ω | finiteShapeSites ω = F.val} := by
    ext ω
    constructor
    · intro hw
      exact mem_iUnion.mpr ⟨⟨finiteShapeSites ω,hw⟩,rfl⟩
    · intro hw
      obtain ⟨F,hF⟩ := mem_iUnion.mp hw
      change f (finiteShapeSites ω) ∈ s
      rw [show finiteShapeSites ω = F.val from hF]
      exact F.property
  rw [E]
  exact MeasurableSet.iUnion fun F => finiteShapeSites_fiber F.val

def exactShapeWeakLaw (p : Set.Icc (0:ℝ) 1) (n : ℕ) (R : ℝ) (pos : 0<fullVolumeMass p n) :
    ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)) :=
  (exactShapeSource p n pos).map (exactShapeEmpirical R)

private def ballDefect (k : ℕ) : BoundedContinuousFunction (ℝ×ℝ) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u => min 1 (max 0 (‖shapePhysicalChart u‖-(k:ℝ))))
    (continuous_const.min (continuous_const.max (continuous_shapePhysicalChart.norm.sub continuous_const)))
    1 (fun _ => by rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]; exact min_le_left _ _)

private theorem ballDefect_nonneg (k : ℕ) (u : ℝ×ℝ) : 0≤ballDefect k u :=
  le_min zero_le_one (le_max_left _ _)

private theorem ballDefect_eq_zero (k : ℕ) (u : ℝ×ℝ) :
    ballDefect k u=0 ↔ ‖shapePhysicalChart u‖≤(k:ℝ) := by
  change min 1 (max 0 (‖shapePhysicalChart u‖-(k:ℝ)))=0 ↔ _
  constructor
  · intro h
    by_contra hn
    have H : 0<min 1 (max 0 (‖shapePhysicalChart u‖-(k:ℝ))) := lt_min zero_lt_one
      ((sub_pos.mpr (lt_of_not_ge hn)).trans_le (le_max_right _ _))
    exact H.ne' h
  · intro h
    rw [max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one]

theorem isClosed_shapeGood (k : ℕ) : IsClosed (shapeGood k) := by
  have eq : shapeGood k={μ : FiniteMeasure (ℝ×ℝ) | μ.mass=1} ∩
      {μ | (∫ u, ballDefect k u ∂(μ:Measure (ℝ×ℝ)))=0} := by
    ext μ
    change (μ.mass=1 ∧ ∀ᵐ u ∂(μ:Measure (ℝ×ℝ)), ‖shapePhysicalChart u‖≤(k:ℝ)) ↔
      (μ.mass=1 ∧ (∫ u, ballDefect k u ∂(μ:Measure (ℝ×ℝ)))=0)
    rw [integral_eq_zero_iff_of_nonneg (ballDefect_nonneg k) (BoundedContinuousFunction.integrable _ _)]
    exact and_congr_right (fun _ => ⟨fun h => h.mono (fun u hu => (ballDefect_eq_zero k u).mpr hu),
      fun h => h.mono (fun u hu => (ballDefect_eq_zero k u).mp hu)⟩)
  rw [eq]
  exact (isClosed_eq FiniteMeasure.continuous_mass continuous_const).inter
    (isClosed_eq (FiniteMeasure.continuous_integral_boundedContinuousFunction (ballDefect k)) continuous_const)

/-- A continuous real defect with exactly the bad-support event as its
positive set. This lets the real-line portmanteau theorem transfer the
tail, without assuming that the finite-measure space is metrizable. -/
def shapeSupportDefect (k : ℕ) (μ : FiniteMeasure (ℝ×ℝ)) : ℝ :=
  |(μ.mass:ℝ)-1| + ∫ u, ballDefect k u ∂(μ:Measure (ℝ×ℝ))

theorem continuous_shapeSupportDefect (k : ℕ) : Continuous (shapeSupportDefect k) :=
  ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).sub continuous_const).abs.add
    (FiniteMeasure.continuous_integral_boundedContinuousFunction (ballDefect k))

theorem shapeSupportDefect_eq_zero (k : ℕ) (μ : FiniteMeasure (ℝ×ℝ)) :
    shapeSupportDefect k μ=0 ↔ μ∈shapeGood k := by
  have nn₁ : 0≤|(μ.mass:ℝ)-1| := abs_nonneg _
  have nn₂ : 0≤∫ u, ballDefect k u ∂(μ:Measure (ℝ×ℝ)) := integral_nonneg (ballDefect_nonneg k)
  unfold shapeSupportDefect
  rw [add_eq_zero_iff_of_nonneg nn₁ nn₂,abs_eq_zero,sub_eq_zero]
  change ((μ.mass:ℝ)=1 ∧ (∫ u, ballDefect k u ∂(μ:Measure (ℝ×ℝ)))=0) ↔ _
  unfold shapeGood
  rw [integral_eq_zero_iff_of_nonneg (ballDefect_nonneg k) (BoundedContinuousFunction.integrable _ _)]
  constructor
  · rintro ⟨hm,h⟩
    exact ⟨by exact_mod_cast hm,h.mono (fun u hu => (ballDefect_eq_zero k u).mp hu)⟩
  · rintro ⟨hm,h⟩
    exact ⟨by exact_mod_cast hm,h.mono (fun u hu => (ballDefect_eq_zero k u).mpr hu)⟩

theorem shapeGood_compl_defect (k : ℕ) : (shapeGood k)ᶜ=(shapeSupportDefect k) ⁻¹' Ioi 0 := by
  ext μ
  change μ∉shapeGood k ↔ 0<shapeSupportDefect k μ
  rw [←shapeSupportDefect_eq_zero]
  have nn : 0≤shapeSupportDefect k μ := add_nonneg (abs_nonneg _) (integral_nonneg (ballDefect_nonneg k))
  exact ⟨fun h => lt_of_le_of_ne nn (Ne.symm h),fun h => h.ne'⟩

theorem shapeGood_tail_limit {P : ℕ→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    {ν : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))} (weak : Tendsto P atTop (𝓝 ν))
    (k : ℕ) {b : ℝ≥0∞}
    (tail : ∀ n, (P n:Measure (FiniteMeasure (ℝ×ℝ))) (shapeGood k)ᶜ≤b) :
    (ν:Measure (FiniteMeasure (ℝ×ℝ))) (shapeGood k)ᶜ≤b := by
  let f := shapeSupportDefect k
  have cf : Continuous f := continuous_shapeSupportDefect k
  have W : Tendsto (fun n => (P n).map f) atTop (𝓝 (ν.map f)) :=
    ((ProbabilityMeasure.continuous_map cf).tendsto ν).comp weak
  have H := ProbabilityMeasure.le_liminf_measure_open_of_tendsto W (isOpen_Ioi : IsOpen (Ioi (0:ℝ)))
  have eq (μ : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))) :
      (μ.map f:Measure ℝ) (Ioi 0)=(μ:Measure (FiniteMeasure (ℝ×ℝ))) (shapeGood k)ᶜ := by
    rw [ProbabilityMeasure.map_apply' _ cf.measurable.aemeasurable measurableSet_Ioi,shapeGood_compl_defect]
  simp_rw [eq] at H
  exact H.trans (liminf_le_of_frequently_le' (Frequently.of_forall tail))

theorem actualShapeGood_of_radius {n : ℕ} (hn : 0<n) {ω : Config} (hω : clusterVolume ω=(n:ℕ∞))
    (k : ℕ) (hρ : clusterRadius ω≤ENNReal.ofReal ((k:ℝ)/2*shapeNaturalScale n)) :
    exactShapeEmpirical (shapeNaturalScale n) ω∈shapeGood k := by
  refine ⟨shapeNaturalScale_mass hn hω,?_⟩
  have H := exactShapeEmpirical_ae_physical_ball (shapeNaturalScale_pos hn) (show 0≤(k:ℝ)/2 by positivity) hρ
  exact H.mono fun u hu => by linarith

theorem exactShapeWeakLaw_bad_le_radius (p : Set.Icc (0:ℝ) 1) {n : ℕ} (hn : 0<n)
    (pos : 0<fullVolumeMass p n) (k : ℕ) :
    (exactShapeWeakLaw p n (shapeNaturalScale n) pos : Measure (FiniteMeasure (ℝ×ℝ))) (shapeGood k)ᶜ ≤
      (exactShapeSource p n pos : Measure Config) {ω | ENNReal.ofReal ((k:ℝ)/2*shapeNaturalScale n)≤clusterRadius ω} := by
  change (Measure.map (exactShapeEmpirical (shapeNaturalScale n)) (exactShapeSource p n pos : Measure Config)) _≤_
  rw [Measure.map_apply (measurable_exactShapeWeakEmpirical _) (isClosed_shapeGood k).measurableSet.compl]
  apply measure_mono_ae
  change ∀ᵐ ω ∂(exactShapeSource p n pos : Measure Config), _
  have hmass : ∀ᵐ ω ∂(exactShapeSource p n pos : Measure Config), clusterVolume ω=(n:ℕ∞) :=
    ae_cond_of_forall_mem ((measurableSet_singleton (n:ℕ∞)).preimage measurable_clusterVolume) (fun _ hx => hx)
  filter_upwards [hmass] with ω hw hbad
  by_contra h
  have rad : clusterRadius ω≤ENNReal.ofReal ((k:ℝ)/2*shapeNaturalScale n) := (lt_of_not_ge h).le
  exact hbad (actualShapeGood_of_radius hn hw k rad)

#print axioms exactShapeWeakLaw_bad_le_radius
#print axioms isClosed_shapeGood
end KiwiLean.R404.Triangular
end
