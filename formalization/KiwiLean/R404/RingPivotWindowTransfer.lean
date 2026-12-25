import KiwiLean.R404.RingFiniteLawTest
import KiwiLean.R404.RingPivotMassRead
/-! Arbitrary dependent finite pivotal masks admit whole-measure and
arbitrary observation-window moment bounds directly under the actual
pushforward law. There is no continuity-set restriction on the window. -/
noncomputable section
namespace KiwiLean.R404.GPSBump
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
variable {Z I Ω:Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
 [MeasurableSpace Ω] [MeasurableSpace (FiniteMeasure Z)] [MeasurableSingletonClass (FiniteMeasure Z)]
theorem window_power_of_mask (m:ProbabilityMeasure Ω) (S:Finset I) (a:ℝ≥0)
    (z:I→Z) (A:I→Set Ω) (ma:∀i∈S,MeasurableSet (A i)) (U:Set Z) (k:ℕ)
    (X:Ω→ℝ) (ix:Integrable X (m:Measure Ω))
    (major:∀w,((a:ℝ)*((S.filter (fun i=> w∈A i)).card:ℝ))^k ≤ X w) :
    let ν:=m.map (pivots S a z A)
    Integrable (fun v:FiniteMeasure Z=>(v:Measure Z).real U ^ k) (ν:Measure (FiniteMeasure Z)) ∧
    (∫v:FiniteMeasure Z, (v:Measure Z).real U ^ k ∂(ν:Measure (FiniteMeasure Z)))≤
       ∫w,X w ∂(m:Measure Ω) := by
  let F:=pivots S a z A
  let g (v:FiniteMeasure Z):ℝ := (v:Measure Z).real U ^ k
  have fm:Measurable F:=measurable_pivots S a z A ma
  have full:∀w:Ω,F w∈Set.range (selectAtoms S a z):=fun w=>⟨siteBits S A w,rfl⟩
  have test : AEStronglyMeasurable g ((m:Measure Ω).map F):=
    finite_law_test fm (Set.finite_range _) full _
  have sub (w:Ω):g (F w)≤X w:=by
    have le : (F w:Measure Z).real U ≤ ((F w).mass:ℝ) :=
      NNReal.coe_le_coe.mpr ((F w).apply_le_mass U)
    apply (pow_le_pow_left₀ measureReal_nonneg le k).trans
    rw [show ((F w).mass:ℝ) = _ from literal_pivots_mass S a z A w]
    exact major w
  have ig:Integrable (g ∘ F) (m:Measure Ω) := ix.mono' (test.comp_aemeasurable fm.aemeasurable)
    (Eventually.of_forall (fun w=> (abs_of_nonneg (pow_nonneg measureReal_nonneg k)).trans_le (sub w)))
  dsimp only
  rw [ProbabilityMeasure.toMeasure_map]
  exact ⟨(integrable_map_measure test fm.aemeasurable).mpr ig,
    (integral_map fm.aemeasurable test).trans_le (integral_mono ig ix sub)⟩
#print axioms window_power_of_mask
end KiwiLean.R404.GPSBump
