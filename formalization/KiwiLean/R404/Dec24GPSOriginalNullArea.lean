import KiwiLean.R404.Dec24GPSMicroscopicFirstMoment
import KiwiLean.R404.Dec23RawAreaAtoms
import KiwiLean.R404.Dec24GPSFirstMomentContinuity
import KiwiLean.R404.Dec24GPSLatticeMosaic
import KiwiLean.R404.Dec24GPSAreaRatio

/-! Every fixed deterministic compact Lebesgue-null subset of the
observation chart has zero limiting GPS annular area almost surely.
This does not say the random area measure is pathwise absolutely
continuous; the probability-one set may depend on the deterministic K. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Metric MeasureTheory Real Pivotal KiwiLean.R398.Arm
open KiwiLean.R404.UnmarkedArea KiwiLean.R404.Triangular.AreaAmplitude
open scoped ENNReal NNReal Topology BoundedContinuousFunction Classical BigOperators

/-- Literal GPS area before any stencil data is present: the critical sites in
the inner disk whose cluster of closed hexagons meets the outer circle. -/
def rawAnnulusMass (R b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (a : ℝ≥0) (w : Config) : FiniteMeasure (ℝ × ℝ) :=
  areaClusterMeasure R a (((finite_circleReadBoard (R • asComplex c) (R*b/4-1)).toFinset).filter
    (fun z => occupiedCircleGate (R • asComplex c) (R*b) w z))

def areaBoard (R b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :=
  (finite_circleReadBoard (R • asComplex c) (R*b/4-1)).toFinset

theorem physical_area_test (R b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (a : ℝ≥0)
    (φ : (ℝ × ℝ) →ᵇ ℝ≥0) (v : ArmLabels) :
    ((rawAnnulusMass R b c a (shortcutThresholdConfig critical v)).testAgainstNN φ : ℝ) =
    (a : ℝ)*microscopicGPSRead (R • asComplex c) (R*b) (areaBoard R b c)
      (fun z => (φ (areaPoint R z) : ℝ)) v := by
  rw [rawAnnulusMass,areaClusterMeasure_eval,NNReal.coe_mul,NNReal.coe_sum]
  congr 1
  unfold microscopicGPSRead areaBoard
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  simp [Set.indicator]

theorem physical_area_test_integrable (R b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (a : ℝ≥0)
    (φ : (ℝ × ℝ) →ᵇ ℝ≥0) :
    Integrable (fun v => ((rawAnnulusMass R b c a (shortcutThresholdConfig critical v)).testAgainstNN φ : ℝ))
      shortcutUniformProduct := by
  simp_rw [physical_area_test]
  exact (microscopicGPSRead_integrable _ _ _ _).const_mul _

theorem physical_area_first_moment {R b : ℝ} (large : 4 ≤ R*b) (c : EuclideanSpace ℝ (Fin 2))
    (a : ℝ≥0) (φ : (ℝ × ℝ) →ᵇ ℝ≥0) :
    (∫v, ((rawAnnulusMass R b c a (shortcutThresholdConfig critical v)).testAgainstNN φ : ℝ) ∂shortcutUniformProduct)
      ≤ (a:ℝ) * (diskProb (R*b/2) * ∑ z∈areaBoard R b c, (φ (areaPoint R z) : ℝ)) := by
  simp_rw [physical_area_test]
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ a.coe_nonneg
  apply original_gps_first_moment large (areaBoard R b c) _ _ (fun z _ => (φ _).coe_nonneg)
  intro z hz
  have inside := (finite_circleReadBoard (R • asComplex c) (R*b/4-1)).mem_toFinset.mp hz
  change dist (center z) (R • asComplex c) ≤ R*b/4-1+1 at inside
  rwa [sub_add_cancel] at inside

def originalGPSCount {R den : ℝ} (rp : 0 < R) (dp : 0 < den) : ℝ≥0 :=
  ⟨(R⁻¹)^2/den,by positivity⟩

private theorem areaPoint_as_lattice (R : ℝ) (z : Site) :
    areaPoint R z = R⁻¹ • gpsMeshSite z := by
  rw [areaPoint_coordinates]
  apply Prod.ext
  · change (z.1:ℝ)/R = R⁻¹*(z.1:ℝ); ring
  · change (z.2:ℝ)/R = R⁻¹*(z.2:ℝ); ring

/-- The state component can be arbitrary: the only probabilistic input
here is the ordinary weak limit of records containing the original area
measure. The normalizer comparison is the thin corollary of R398. -/
theorem native_subannulus_null_for_compact_sets {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (A : Z → FiniteMeasure (ℝ × ℝ))
    (ca : Continuous A) (μ : ProbabilityMeasure Z)
    (raw : ℕ → ArmLabels → Z) (mr : ∀ n, Measurable (raw n))
    (conv : Tendsto (fun n => ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩ : ProbabilityMeasure ArmLabels) (raw n))
      atTop (𝓝 μ)) {R : ℕ → ℝ} (rp : ∀ n, 0 < R n) (grow : Tendsto R atTop atTop)
    {b : ℝ} (bp : 0 < b) (c : EuclideanSpace ℝ (Fin 2)) {p k : ℝ} (kp : 0 < k)
    (positive : ∀ r : ℝ, 0 < r → 0 < gpsAreaBox r)
    (box : Tendsto (fun r : ℝ => r^p*gpsAreaBox r) atTop (𝓝 k))
    (dominated : ∀ n v (φ : (ℝ × ℝ) →ᵇ ℝ≥0), (A (raw n v)).testAgainstNN φ ≤
      (rawAnnulusMass (R n) b c (originalGPSCount (rp n) (positive _ (rp n)))
        (shortcutThresholdConfig critical v)).testAgainstNN φ)
    (K : Set (ℝ × ℝ)) (compact : IsCompact K) (null : (volume : Measure (ℝ × ℝ)) K = 0) :
    ∀ᵐ z ∂(μ : Measure Z), (A z : Measure (ℝ × ℝ)) K = 0 := by
  obtain ⟨C,Cp,bound⟩ := disk_to_original_area_eventually_bounded kp box positive bp
  apply null_area_from_microscopic_first_moments A ca conv K compact.isClosed.measurableSet
  intro ε ep
  obtain ⟨φ,one,thin⟩ := compact_null_microscopic_tents K compact null (div_pos ep Cp)
  refine ⟨φ,one,?_⟩
  have big : ∀ᶠ n in atTop, 4 ≤ R n*b := (grow.atTop_mul_const bp).eventually (eventually_ge_atTop (4:ℝ))
  filter_upwards [grow.eventually bound,grow.eventually thin,big] with n ratio mesh large
  let a := originalGPSCount (rp n) (positive _ (rp n))
  let W := areaBoard (R n) b c
  let S := ∑ z∈W, (φ (areaPoint (R n) z) : ℝ)
  have nn : 0 ≤ S := Finset.sum_nonneg (fun z _ => (φ _).coe_nonneg)
  have tile : ((R n)⁻¹)^2*S ≤ ε/C := by simpa only [S,areaPoint_as_lattice] using mesh W
  let T (v : ArmLabels) : ℝ := ((rawAnnulusMass (R n) b c a (shortcutThresholdConfig critical v)).testAgainstNN φ : ℝ)
  let μ₀ : ProbabilityMeasure ArmLabels := ⟨shortcutUniformProduct,inferInstance⟩
  change (∫z, cappedAreaTest A ca φ z ∂((μ₀ : Measure ArmLabels).map (raw n))) ≤ ε
  rw [integral_map (mr n).aemeasurable (cappedAreaTest A ca φ).continuous.aestronglyMeasurable]
  have dom (v) : cappedAreaTest A ca φ (raw n v) ≤ T v := by
    change min 1 (↑((A (raw n v)).testAgainstNN φ) : ℝ) ≤ _
    exact (min_le_right _ _).trans (NNReal.coe_le_coe.mpr (dominated n v φ))
  have mi : Integrable (fun v => cappedAreaTest A ca φ (raw n v)) shortcutUniformProduct :=
    (integrable_const (1:ℝ)).mono'
      (((cappedAreaTest A ca φ).continuous.measurable.comp (mr n)).aestronglyMeasurable)
      (ae_of_all _ fun v => by
        change ‖min 1 (↑((A (raw n v)).testAgainstNN φ) : ℝ)‖ ≤ 1
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (((A (raw n v)).testAgainstNN φ).coe_nonneg))]
        exact min_le_left _ _)
  have mi2 : Integrable T shortcutUniformProduct := physical_area_test_integrable _ _ _ _ _
  calc
    _ ≤ ∫v, T v ∂shortcutUniformProduct := integral_mono mi mi2 dom
    _ ≤ (a:ℝ)*(diskProb (R n*b/2)*S) := physical_area_first_moment large c a φ
    _ ≤ (a:ℝ)*((C*gpsAreaBox (R n))*S) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ratio nn) a.coe_nonneg
    _ = ((R n)⁻¹^2*S)*C := by
      change ((R n)⁻¹^2 / gpsAreaBox (R n))*((C*gpsAreaBox (R n))*S) = _
      field_simp [(positive _ (rp n)).ne']
    _ ≤ ε := (le_div_iff₀ Cp).mp tile

/-- The state component can be arbitrary: the only probabilistic input
here is the ordinary weak limit of records containing the original area
measure. The normalizer comparison is the thin corollary of R398. -/
theorem native_annulus_null_for_compact_sets {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (A : Z → FiniteMeasure (ℝ × ℝ))
    (ca : Continuous A) (μ : ProbabilityMeasure Z)
    (raw : ℕ → ArmLabels → Z) (mr : ∀ n, Measurable (raw n))
    (conv : Tendsto (fun n => ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩ : ProbabilityMeasure ArmLabels) (raw n))
      atTop (𝓝 μ)) {R : ℕ → ℝ} (rp : ∀ n, 0 < R n) (grow : Tendsto R atTop atTop)
    {b : ℝ} (bp : 0 < b) (c : EuclideanSpace ℝ (Fin 2)) {p k : ℝ} (kp : 0 < k)
    (positive : ∀ r : ℝ, 0 < r → 0 < gpsAreaBox r)
    (box : Tendsto (fun r : ℝ => r^p*gpsAreaBox r) atTop (𝓝 k))
    (identity : ∀ n v, A (raw n v) = rawAnnulusMass (R n) b c
      (originalGPSCount (rp n) (positive _ (rp n))) (shortcutThresholdConfig critical v))
    (K : Set (ℝ × ℝ)) (compact : IsCompact K) (null : (volume : Measure (ℝ × ℝ)) K = 0) :
    ∀ᵐ z ∂(μ : Measure Z), (A z : Measure (ℝ × ℝ)) K = 0 := by
  exact native_subannulus_null_for_compact_sets A ca μ raw mr conv rp grow bp c kp positive box
    (fun n v φ => by rw [identity]) K compact null

#print axioms physical_area_first_moment
#print axioms native_annulus_null_for_compact_sets
end KiwiLean.R404.Triangular.RecordCross
end
