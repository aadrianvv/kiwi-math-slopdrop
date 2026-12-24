import KiwiLean.R404.Dec23RawAreaAtoms
import KiwiLean.R404.TriangularDyadicDecomposition
import Mathlib.Probability.ConditionalProbability

/-! R404 / K1613: the literal finite empirical measure inside an exact
cluster-size fiber. The harmless zero extension on infinite clusters is
never used by the conditional law; no spatial continuum object or moment
convergence is assumed in this construction. Coordinates are axial. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators
namespace KiwiLean.R404.Triangular

def finiteShapeSites (ω : Config) : Finset Site :=
  if h : (originCluster ω).Finite then h.toFinset else ∅

theorem finiteShapeSites_mem_measurable (z : Site) :
    MeasurableSet {ω : Config | z ∈ finiteShapeSites ω} := by
  have E : {ω : Config | z ∈ finiteShapeSites ω} =
      {ω | clusterVolume ω ≠ ⊤} ∩ {ω | z ∈ originCluster ω} := by
    ext ω
    by_cases h : (originCluster ω).Finite
    · simp [finiteShapeSites,h,clusterVolume]
    · simp [finiteShapeSites,h,clusterVolume]
  rw [E]
  exact (((measurableSet_singleton (⊤ : ℕ∞)).preimage measurable_clusterVolume).compl).inter
    (measurableSet_mem_originCluster z)

theorem finiteShapeSites_fiber (F : Finset Site) :
    MeasurableSet {ω : Config | finiteShapeSites ω = F} := by
  have eqn : {ω : Config | finiteShapeSites ω = F} =
      ⋂ z : Site, {ω | (z ∈ finiteShapeSites ω) ↔ z ∈ F} := by
    ext ω
    simp [Finset.ext_iff]
  rw [eqn]
  refine MeasurableSet.iInter fun z => ?_
  by_cases hz : z ∈ F
  · simpa only [hz,iff_true] using finiteShapeSites_mem_measurable z
  · simp only [hz,iff_false]
    exact (finiteShapeSites_mem_measurable z).compl

def exactShapeEmpirical (R : ℝ) (ω : Config) : FiniteMeasure (ℝ × ℝ) :=
  RecordCross.areaClusterMeasure R (Real.toNNReal (R ^ (-volumeExponent))) (finiteShapeSites ω)

theorem measurable_exactShapeEmpirical (R : ℝ) : Measurable (exactShapeEmpirical R) := by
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

theorem exactShapeEmpirical_mass {ω : Config} {n : ℕ} (h : clusterVolume ω = (n:ℕ∞)) (R : ℝ) :
    (exactShapeEmpirical R ω).mass = Real.toNNReal (R ^ (-volumeExponent)) * (n:ℝ≥0) := by
  have hf : (originCluster ω).Finite := Set.encard_ne_top_iff.mp
    (show clusterVolume ω ≠ ⊤ from h.symm ▸ ENat.natCast_ne_top n)
  have hc : hf.toFinset.card = n := by
    rw [← Set.ncard_eq_toFinset_card (originCluster ω) hf]
    change (clusterVolume ω).toNat = n
    rw [h]; simp
  rw [exactShapeEmpirical, RecordCross.areaClusterMeasure_mass, finiteShapeSites, dite_eq_left hf,hc]

def exactShapeSource (p : Set.Icc (0:ℝ) 1) (n : ℕ) (pos : 0 < fullVolumeMass p n) :
    ProbabilityMeasure Config :=
  ⟨(siteLaw p)[| {ω | clusterVolume ω = (n:ℕ∞)}],cond_isProbabilityMeasure (by
    intro hz
    exact pos.ne' (by simp [fullVolumeMass,measureReal_def,hz]))⟩

def exactShapeLaw (p : Set.Icc (0:ℝ) 1) (n : ℕ) (R : ℝ) (pos : 0 < fullVolumeMass p n) :
    ProbabilityMeasure (FiniteMeasure (ℝ × ℝ)) :=
  (exactShapeSource p n pos).map (exactShapeEmpirical R)

theorem ae_exactShapeLaw_mass (p : Set.Icc (0:ℝ) 1) (n : ℕ) (R : ℝ) (pos : 0 < fullVolumeMass p n) :
    ∀ᵐ μ ∂(exactShapeLaw p n R pos : Measure (FiniteMeasure (ℝ × ℝ))),
      μ.mass = Real.toNNReal (R ^ (-volumeExponent)) * (n:ℝ≥0) := by
  have hm : Measurable fun u : FiniteMeasure (ℝ × ℝ) => u.mass :=
    ENNReal.measurable_toNNReal.comp ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe)
  change ∀ᵐ μ ∂Measure.map (exactShapeEmpirical R) (exactShapeSource p n pos : Measure Config), _
  apply (ae_map_iff (measurable_exactShapeEmpirical R).aemeasurable (measurableSet_eq_fun hm measurable_const)).mpr
  exact ae_cond_of_forall_mem ((measurableSet_singleton (n:ℕ∞)).preimage measurable_clusterVolume)
    (fun ω hw => exactShapeEmpirical_mass hw R)

#print axioms measurable_exactShapeEmpirical
#print axioms exactShapeEmpirical_mass
#print axioms ae_exactShapeLaw_mass
end KiwiLean.R404.Triangular
