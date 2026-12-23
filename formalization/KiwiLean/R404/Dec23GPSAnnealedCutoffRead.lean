import KiwiLean.R404.Dec23GPSCloudEventLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A genuinely annealed moving cutoff read. At mesh n all initial data
are a measurable function of finitely many old colors, and therefore no
regularity of the empirical event probabilities as a function on an
abstract random-measure space is postulated. A coupling of the *unmarked*
initial data and a.e. null boundary for the graph read suffice. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology BoundedContinuousFunction Classical
namespace KiwiLean.R404.GPSPoisson
variable {X Z:Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]

theorem coupled_cutoff_read {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    {l:Filter ℕ} [l.IsCountablyGenerated]
    {I:ℕ→Type*} [∀n,Countable (I n)] [∀n,MeasurableSpace (I n)] [∀n,MeasurableSingletonClass (I n)]
    (config:∀n,Ω→I n) (mc:∀n,Measurable (config n)) (read:∀n,I n→X×FiniteMeasure Z)
    (target:Ω→X×FiniteMeasure Z) (E:∀j:ℕ,Set (X×Draws j Z)) (m:∀j,MeasurableSet (E j))
    (mesh:∀ᵐ w ∂μ,Tendsto (fun n=>read n (config n w)) l (𝓝 (target w)))
    (regular:∀ᵐ w ∂μ,∀j,(target w).2≠0 ∨ j=0→(rowLaw j (target w):Measure (X×Draws j Z)) (frontier (E j))=0):
    Tendsto (fun n=>∫w,(actualCloud (read n (config n w)).2).real (selected E (read n (config n w)).1) ∂μ) l
      (𝓝 (∫w,(actualCloud (target w).2).real (selected E (target w).1) ∂μ)) :=by
  apply tendsto_integral_filter_of_dominated_convergence (fun _:Ω=>(1:ℝ))
  · apply Eventually.of_forall;intro n
    have mE:Measurable (fun i:I n=>(actualCloud (read n i).2).real (selected E (read n i).1)):=measurable_of_countable _
    exact (mE.comp (mc n)).aestronglyMeasurable
  · apply Eventually.of_forall;intro n;apply Eventually.of_forall;intro w
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans (probReal_univ.le)
  · exact integrable_const 1
  · filter_upwards [mesh,regular] with w H G;exact conditional_selected_limit H E m G

#print axioms coupled_cutoff_read
end KiwiLean.R404.GPSPoisson
