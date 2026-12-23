import KiwiLean.R404.Dec23GPSPhysicalPivotalLaplace

/-! Literal annealed Cox limit of the original near-critical site marks.
Only unmarked pivotal intensities are assumed to converge in law. The
cutoff and test may depend on the entire critical coloring, including
the original color at the chosen point. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction BigOperators
namespace KiwiLean.R404.Triangular.GPSMarks

theorem physical_cox_limit (S : ℕ → Finset Site) (r : ℕ → ℝ) (hr : ∀ n, 0≤ r n)
    (r0 : Tendsto r atTop (𝓝 0)) {T : ℝ} (hT : 0≤T)
    (f : ℕ → Config → Site → ℝ) (mf : ∀ n i, Measurable (fun w => f n w i))
    (hf : ∀ n w i, i ∈ S n → 0 ≤ f n w i)
    (v : ℕ → ProbabilityMeasure ℝ) (limit : ProbabilityMeasure ℝ)
    (scaled : ∀ n, MeasurePreserving
      (fun w => GPSPoisson.intensity (S n) (activatedBias (r n) T (hr n) hT) (whiteWeight (f n) w))
      (siteLaw half) (v n : Measure ℝ)) (weak : Tendsto v atTop (𝓝 limit)) :
    Tendsto (fun n => actualLaplace (S n) (f n) (r n) T (hr n)) atTop
      (𝓝 (∫ x, GPSPoisson.poissonTest x ∂(limit : Measure ℝ))) := by
  let μ : ProbabilityMeasure Config := ⟨siteLaw half,inferInstance⟩
  let q n := activatedBias (r n) T (hr n) hT
  have q0 : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 0) := by
    simpa [q,activatedBias] using (tendsto_const_nhds (x:=(1:ℝ))).sub ((Real.continuous_exp.tendsto _).comp (r0.mul_const T).neg)
  have mwhite (n : ℕ) (i : Site) : Measurable (fun w => whiteWeight (f n) w i) :=
    measurable_const.ite ((measurableSet_singleton true).preimage (measurable_pi_apply i)) (mf n i)
  have nwhite (n) (w : Config) (i : Site) (hi : i ∈ S n) : 0 ≤ whiteWeight (f n) w i := by
    unfold whiteWeight
    split <;> first | exact le_rfl | exact hf n w i hi
  refine (GPSPoisson.annealed_pivotal_laplace (fun _ => μ) S q q0 (fun n => whiteWeight (f n))
    mwhite nwhite v limit scaled weak).congr (fun n => ?_)
  exact (actual_laplace_eq (hr n) hT (S n) (f n) (mf n) (hf n)).symm

#print axioms physical_cox_limit
end KiwiLean.R404.Triangular.GPSMarks
