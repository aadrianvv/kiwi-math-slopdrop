import KiwiLean.R404.Dec23GPSLocalBump

/-! A literal finite point measure of an arbitrary dependent pivotal mask.
Every expected observable is the weighted sum of its one-point pivotal
probabilities. The input events may depend on the *whole* configuration.
The number of possible sites, physical locations, and deterministic
mesh normalization can all vary with the index. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators
namespace KiwiLean.R404.GPSBump

variable {Z I Ω J : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  [MeasurableSpace Ω]

def atom (z : Z) : FiniteMeasure Z := ⟨Measure.dirac z,inferInstance⟩
def selectAtoms (S : Finset I) (a : ℝ≥0) (z : I → Z) (mask : S → Bool) : FiniteMeasure Z :=
  a • ∑ i : S, if mask i then atom (z i) else 0
def siteBits (S : Finset I) (A : I → Set Ω) (w : Ω) (i : S) : Bool :=
  @decide (w ∈ A i.val) (Classical.propDecidable _)
def pivots (S : Finset I) (a : ℝ≥0) (z : I → Z) (A : I → Set Ω) (w : Ω) : FiniteMeasure Z :=
  selectAtoms S a z (siteBits S A w)

omit [TopologicalSpace Z] [OpensMeasurableSpace Z] in
theorem measurable_pivots [MeasurableSpace (FiniteMeasure Z)] (S : Finset I) (a : ℝ≥0)
    (z : I → Z) (A : I → Set Ω) (ma : ∀ i ∈ S, MeasurableSet (A i)) : Measurable (pivots S a z A) := by
  refine (measurable_of_countable (selectAtoms S a z)).comp (Measurable.of_eval (fun i => measurable_to_bool ?_))
  have E : (fun w : Ω => siteBits S A w i) ⁻¹' {true} = A i := by ext w; simp [siteBits]
  exact E ▸ ma i i.property

omit [MeasurableSpace Ω] in
theorem evaluate_pivots (b : Z →ᵇ ℝ) (S : Finset I) (a : ℝ≥0) (z : I → Z)
    (A : I → Set Ω) (w : Ω) :
    evaluate b (pivots S a z A w) = a.val * ∑ i ∈ S, (A i).indicator (fun _ => b (z i)) w := by
  classical
  let m (i : S) : FiniteMeasure Z := if siteBits S A w i then atom (z i) else 0
  change (∫ x, b x ∂((a • ∑ i : S, m i : FiniteMeasure Z):Measure Z)) = _
  rw [FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_sum,integral_smul_nnreal_measure,
    integral_finsetSum_measure (fun (i:S) _ => b.integrable (μ:=(m i:Measure Z)))]
  congr 1
  rw [← Finset.sum_attach S]
  apply Finset.sum_congr rfl
  intro i _
  by_cases yes : w ∈ A i
  · have eq : m i = atom (z i) := by simp [m,siteBits,yes]
    rw [eq,indicator_of_mem yes]
    exact integral_dirac' _ _ b.continuous.stronglyMeasurable
  · simp [m,siteBits,yes]

theorem expected_pivots (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Z →ᵇ ℝ)
    (S : Finset I) (a : ℝ≥0) (z : I → Z) (A : I → Set Ω) (ma : ∀ i ∈ S, MeasurableSet (A i)) :
    (∫ w, evaluate b (pivots S a z A w) ∂μ) =
      a.val * ∑ i ∈ S, μ.real (A i) * b (z i) := by
  simp_rw [evaluate_pivots]
  rw [integral_const_mul,integral_finsetSum _ (fun i hi => (integrable_const (b (z i))).indicator (ma i hi))]
  congr 1
  exact Finset.sum_congr rfl (fun i hi => integral_indicator_const _ (ma i hi))

variable [MeasurableSpace (FiniteMeasure Z)] [OpensMeasurableSpace (FiniteMeasure Z)]

/-- Direct bridge from the fixed-annulus random measure and its inner-window
second moment to convergence of the deterministic, physically normalized
sum, rather than an expected statistic in an unrelated probability model. -/
theorem weighted_sum_limit {l : Filter J} [NeBot l] (μ : J → ProbabilityMeasure Ω)
    (S : J → Finset I) (a : J → ℝ≥0) (z : J → I → Z) (A : J → I → Set Ω)
    (ma : ∀ i j, j ∈ S i → MeasurableSet (A i j)) {v : ProbabilityMeasure (FiniteMeasure Z)}
    (weak : Tendsto (fun i => (μ i).map (pivots (S i) (a i) (z i) (A i))) l (𝓝 v))
    {U : Set Z} (meas : MeasurableSet U) (b : Z →ᵇ ℝ) (nn : ∀ z, 0≤b z)
    (unit : ∀ z, b z≤1) (supp : ∀ z ∉ U, b z=0) {C : ℝ} (hc : 0≤C)
    (moment : ∀ᶠ i in l, Second ((μ i).map (pivots (S i) (a i) (z i) (A i)) : Measure (FiniteMeasure Z))
      (fun m => (m:Measure Z).real U) C) :
    Tendsto (fun i => (a i:ℝ) * ∑ j ∈ S i, (μ i:Measure Ω).real (A i j) * b (z i j)) l
      (𝓝 (∫ m, evaluate b m ∂(v:Measure (FiniteMeasure Z)))) := by
  refine (expected_bump_of_local_second weak meas b nn unit supp hc moment).congr (fun i => ?_)
  rw [ProbabilityMeasure.toMeasure_map]
  exact (integral_map (f:=evaluate b)
    (measurable_pivots (S i) (a i) (z i) (A i) (ma i)).aemeasurable
    (FiniteMeasure.continuous_integral_boundedContinuousFunction b).aestronglyMeasurable).trans
    (expected_pivots (μ i:Measure Ω) b _ _ _ _ (ma i))


#print axioms expected_pivots
#print axioms weighted_sum_limit
end KiwiLean.R404.GPSBump
