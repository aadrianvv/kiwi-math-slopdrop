import KiwiLean.R404.Dec23GPSBumpExpectation
import KiwiLean.R404.Dec23GPSAnnealedPivotal
import KiwiLean.R404.ShortcutWeakVaryingClock

/-! No moment assumption is needed to pass the marked *Laplace* tests.
Unlike real expectations of mass, the final observable is bounded.
The microscopic rate coefficient is allowed to move independently of
the law, including a zero limiting time. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction
namespace KiwiLean.R404.GPSBump

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  [MeasurableSpace (FiniteMeasure Z)] [OpensMeasurableSpace (FiniteMeasure Z)]

theorem scaled_measure_laplace {μ : ℕ → ProbabilityMeasure (FiniteMeasure Z)}
    {ν : ProbabilityMeasure (FiniteMeasure Z)} (weak : Tendsto μ atTop (𝓝 ν))
    (b : Z →ᵇ ℝ) (nn : ∀ z,0≤b z) {c : ℕ → ℝ} {a : ℝ} (pos : ∀ n, 0≤c n) (ha : 0≤a)
    (rate : Tendsto c atTop (𝓝 a)) :
    Tendsto (fun n => ∫ m, Real.exp (-(c n*evaluate b m)) ∂(μ n:Measure (FiniteMeasure Z))) atTop
      (𝓝 (∫ m, Real.exp (-(a*evaluate b m)) ∂(ν:Measure (FiniteMeasure Z)))) := by
  let F : FiniteMeasure Z → ℝ := evaluate b
  have C : Continuous F := FiniteMeasure.continuous_integral_boundedContinuousFunction b
  have N (m) : 0≤F m := integral_nonneg nn
  let P (p : ProbabilityMeasure (FiniteMeasure Z)) := p.map F
  let Q (p : ProbabilityMeasure (FiniteMeasure Z)) (k : ℝ) := (P p).map (fun x => k*x)
  have wp : Tendsto (fun n => P (μ n)) atTop (𝓝 (P ν)) := (ProbabilityMeasure.continuous_map C).continuousAt.tendsto.comp weak
  have mp (k : ℝ) : Measurable (fun x : ℝ => k*x) := measurable_const.mul measurable_id
  have wq : Tendsto (fun n => Q (μ n) (c n)) atTop (𝓝 (Q ν a)) :=
    tendsto_probabilityMeasure_of_varying_map wp (fun n x => c n *x) (fun x => a*x)
      (fun n => ⟨mp _,rfl⟩) ⟨mp _,rfl⟩ ∅ (measure_empty) (fun _ _ _ seq x _ => (rate.comp seq).mul x)
  have H (p : ProbabilityMeasure (FiniteMeasure Z)) (k : ℝ) (hk : 0≤k) :
      (∫ x, GPSPoisson.poissonTest x ∂(Q p k : Measure ℝ)) =
      ∫ m, Real.exp (-(k*evaluate b m)) ∂(p : Measure (FiniteMeasure Z)) := by
    change (∫ x, GPSPoisson.poissonTest x ∂(((p:Measure (FiniteMeasure Z)).map F).map (fun x => k*x))) = _
    rw [integral_map (mp _).aemeasurable GPSPoisson.poissonTest.continuous.aestronglyMeasurable]
    have I := integral_map (φ:=F) (μ:=(p:Measure (FiniteMeasure Z))) (f:=fun x : ℝ => GPSPoisson.poissonTest (k*x))
      C.measurable.aemeasurable (GPSPoisson.poissonTest.continuous.measurable.comp (mp k)).aestronglyMeasurable
    refine I.trans ?_
    apply integral_congr_ae (Eventually.of_forall (fun m => ?_))
    change Real.exp (-max 0 (k*F m)) = _
    rw [max_eq_right (mul_nonneg hk (N m))]
  have l := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp wq GPSPoisson.poissonTest
  rw [H ν a ha] at l
  exact l.congr (fun n => H (μ n) (c n) (pos n))

#print axioms scaled_measure_laplace
end KiwiLean.R404.GPSBump
