import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! The quantitative input actually supplied by a pivotal-measure theorem:
weak convergence of the unmarked random finite measures and a uniform
second moment imply convergence of **unbounded** expected bump evaluations.
No scalar mean of the limit and no coupling are postulated. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators
namespace KiwiLean.R404.GPSBump

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
def clip (g : X → ℝ) (hg : Continuous g) (nonneg : ∀ x, 0≤g x) (n : ℕ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (g x) n) (hg.min continuous_const) n
    (fun x => (abs_of_nonneg (le_min (nonneg x) (Nat.cast_nonneg n))).trans_le (min_le_right _ _))

def Second (μ : Measure X) (g : X → ℝ) (C : ℝ) :=
  Integrable (fun x => g x ^ 2) μ ∧ (∫ x, g x ^ 2 ∂μ) ≤ C

theorem limit_second {l : Filter ι} [NeBot l] {p : ι → ProbabilityMeasure X} {v : ProbabilityMeasure X}
    (weak : Tendsto p l (𝓝 v)) {g : X → ℝ} (gc : Continuous g) {C : ℝ} (hc : 0 ≤ C)
    (sec : ∀ᶠ i in l, Second (p i : Measure X) g C) : Second (v:Measure X) g C := by
  let f (x : X) := g x ^ 2
  have cf : Continuous f := gc.pow 2
  have nn (x : X) : 0≤f x := sq_nonneg _
  let fN (n : ℕ) := clip f cf nn n
  have M (n : ℕ) : (∫ x, fN n x ∂(v:Measure X)) ≤ C := by
    apply le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak (fN n))
    filter_upwards [sec] with i hi
    exact (integral_mono ((fN n).integrable (μ:=(p i:Measure X))) hi.1 (fun _ => min_le_left _ _)).trans hi.2
  have le : (∫⁻ x, ENNReal.ofReal (f x) ∂(v:Measure X)) ≤ ENNReal.ofReal C := by
    have limit (x : X) : ENNReal.ofReal (f x) = ⨆ n, ENNReal.ofReal (fN n x) := by
      obtain ⟨n,hn⟩ := exists_nat_ge (f x)
      refine le_antisymm ?_ (iSup_le (fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)))
      have eq : fN n x = f x := min_eq_left hn
      exact eq ▸ le_iSup (fun n => ENNReal.ofReal (fN n x)) n
    simp_rw [limit]
    rw [lintegral_iSup (fun n => (fN n).continuous.measurable.ennreal_ofReal)
      (fun a b hab x => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hab)))]
    refine iSup_le (fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((fN n).integrable (μ:=(v:Measure X)))
      (Eventually.of_forall (fun x => le_min (nn x) (Nat.cast_nonneg n)))]
    exact ENNReal.ofReal_le_ofReal (M n)
  have int : Integrable f (v:Measure X) := ⟨cf.measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall nn)).mpr (le.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal int (Eventually.of_forall nn)] at le
  exact ⟨int,(ENNReal.ofReal_le_ofReal_iff hc).mp le⟩

private theorem error {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ}
    (gc : Continuous g) (nn : ∀ x, 0 ≤ g x) {C : ℝ} (M : Second μ g C) {n : ℕ} (hn : 0<(n:ℝ)) :
    dist (∫ x, g x ∂μ) (∫ x, clip g gc nn n x ∂μ) ≤ C/(n:ℝ) := by
  have ig : Integrable g μ := ((integrable_const 1).add M.1).mono' gc.measurable.aestronglyMeasurable
    (Eventually.of_forall (fun x => by change |g x| ≤ 1+g x^2; rw [abs_of_nonneg (nn x)]; nlinarith only [sq_nonneg (g x-1/2)]))
  let k := clip g gc nn n
  have ik := k.integrable (μ:=μ)
  have little (x : X) : g x-k x ≤ g x^2/(n:ℝ) := by
    change g x-min (g x) n ≤ _
    by_cases h : g x ≤ n
    · rw [min_eq_left h,sub_self]; positivity
    · rw [min_eq_right (not_le.mp h).le,le_div_iff₀ hn]
      have h' := mul_le_mul_of_nonneg_left (not_le.mp h).le (nn x)
      nlinarith only [h',sq_nonneg (n:ℝ)]
  have bound := integral_mono (ig.sub ik) (M.1.div_const (n:ℝ)) little
  change (∫ x, g x-k x ∂μ) ≤ _ at bound
  rw [integral_sub ig ik,integral_div] at bound
  have order := integral_mono ik ig (fun x => (min_le_left (g x) (n:ℝ) : k x ≤ g x))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr order)]
  exact bound.trans (div_le_div_of_nonneg_right M.2 hn.le)

theorem expected_of_second {l : Filter ι} [NeBot l] {p : ι → ProbabilityMeasure X} {v : ProbabilityMeasure X}
    (weak : Tendsto p l (𝓝 v)) {g : X → ℝ} (gc : Continuous g) (nn : ∀ x, 0≤g x) {C : ℝ} (hc : 0 ≤ C)
    (sec : ∀ᶠ i in l, Second (p i : Measure X) g C) :
    Tendsto (fun i => ∫ x, g x ∂(p i:Measure X)) l (𝓝 (∫ x, g x ∂(v:Measure X))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (max (0:ℝ) (3*C/ε))
  have kn : 0 < (k:ℝ) := (le_max_left _ _).trans_lt hk
  have small : C/(k:ℝ) < ε/3 := by
    have h := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hk)
    exact (div_lt_iff₀ kn).mpr (by linarith only [h])
  let T := clip g gc nn k
  have lT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak T
  have last := (error gc nn (limit_second weak gc hc sec) kn).trans_lt small
  rw [dist_comm] at last
  filter_upwards [sec,Metric.tendsto_nhds.mp lT (ε/3) (by positivity)] with i hi h
  have first := (error gc nn hi kn).trans_lt small
  exact (dist_triangle4 _ (∫ x, T x ∂(p i:Measure X)) (∫ x, T x ∂(v:Measure X)) _).trans_lt
    (by change dist (∫ x, g x ∂(p i:Measure X)) _ + _ + dist (∫ x, T x ∂(v:Measure X)) (∫ x, g x ∂(v:Measure X)) < ε
        dsimp [T] at *; linarith only [first,h,last])

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  [MeasurableSpace (FiniteMeasure Z)] [OpensMeasurableSpace (FiniteMeasure Z)]

def evaluate (b : Z →ᵇ ℝ) (m : FiniteMeasure Z) : ℝ := ∫ z, b z ∂(m:Measure Z)
theorem expected_bump {l : Filter ι} [NeBot l] {p : ι → ProbabilityMeasure (FiniteMeasure Z)}
    {v : ProbabilityMeasure (FiniteMeasure Z)} (weak : Tendsto p l (𝓝 v))
    (b : Z →ᵇ ℝ) (positive : ∀ z, 0≤b z) {C : ℝ} (hc : 0≤C)
    (moment : ∀ᶠ i in l, Second (p i : Measure (FiniteMeasure Z)) (evaluate b) C) :
    Tendsto (fun i => ∫ m, evaluate b m ∂(p i:Measure (FiniteMeasure Z))) l
      (𝓝 (∫ m, evaluate b m ∂(v:Measure (FiniteMeasure Z)))) :=
  expected_of_second weak (FiniteMeasure.continuous_integral_boundedContinuousFunction b)
    (fun _ => integral_nonneg positive) hc moment

#print axioms limit_second
#print axioms expected_bump
end KiwiLean.R404.GPSBump
