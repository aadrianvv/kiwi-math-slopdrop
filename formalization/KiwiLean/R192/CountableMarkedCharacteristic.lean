import KiwiLean.R192.FiniteMarkedCharacteristic

/-!
# R192: countable characteristic functional from independent pieces

This uses dominated convergence with the constant norm-one bound
on the phases. The deterministic complex decrements are genuinely
summable on the common finite partition; the signed random series
is assumed summable almost surely and then used as a real sum.
-/

set_option autoImplicit false

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology

namespace KiwiLean.R192.CountableMarkedCharacteristic

open FiniteMarkedCharacteristic

private theorem continuous_phase : Continuous phase :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.const_mul Complex.I)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem finite_phase {X : ℕ → Ω → ℝ} (Xm : ∀ i, Measurable (X i))
    (ind : iIndepFun X μ) (c : ℕ → ℂ) (pieces : ∀ i,
      (∫ ω, phase (X i ω) ∂μ) = Complex.exp (c i)) (s : Finset ℕ) :
    (∫ ω, phase (∑ i ∈ s, X i ω) ∂μ) = Complex.exp (∑ i ∈ s, c i) := by
  have folded := (ind.restrict s).integral_fun_prod_comp (fun i => (Xm i.1).aemeasurable)
    (fun _ => measurable_phase.aestronglyMeasurable)
  have packed : (∫ ω, ∏ i : s, phase (X i.1 ω) ∂μ) =
      ∏ i : s, ∫ ω, phase (X i.1 ω) ∂μ := by
    simpa only [Finset.restrict, Function.comp_apply] using folded
  calc
    _ = ∫ ω, ∏ i : s, phase (X i.1 ω) ∂μ := by
      exact integral_congr_ae (ae_of_all _ fun ω => by
        change phase (∑ i ∈ s, X i ω) = ∏ i : s, phase (X i.1 ω)
        rw [phase_finsetSum]
        exact (Finset.prod_coe_sort s (fun i => phase (X i ω))).symm)
    _ = ∏ i : s, ∫ ω, phase (X i.1 ω) ∂μ := packed
    _ = ∏ i ∈ s, ∫ ω, phase (X i ω) ∂μ :=
      Finset.prod_coe_sort s (fun i => ∫ ω, phase (X i ω) ∂μ)
    _ = _ := by simp_rw [pieces, ← Complex.exp_sum]

/-- Independent real piece sums may be reassembled in the complex
characteristic functional with no sign restriction. -/
theorem char_of_independent_pieces {X : ℕ → Ω → ℝ} (Xm : ∀ i, Measurable (X i))
    (ind : iIndepFun X μ) (finite : ∀ᵐ ω ∂μ, Summable (fun n => X n ω))
    (c : ℕ → ℂ) (cs : Summable c) (pieces : ∀ i, (∫ ω, phase (X i ω) ∂μ) = Complex.exp (c i)) :
    (∫ ω, phase (∑' n, X n ω) ∂μ) = Complex.exp (∑' i, c i) := by
  have lim := tendsto_integral_of_dominated_convergence
      (F := fun n ω => phase (∑ i ∈ Finset.range n, X i ω))
      (f := fun ω => phase (∑' i, X i ω)) (μ := μ) (fun _ => (1 : ℝ))
      (fun n => (measurable_phase.comp (Finset.measurable_sum (Finset.range n)
        (fun i _ => Xm i))).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => ae_of_all _ fun ω => (norm_phase (∑ i ∈ Finset.range n, X i ω)).le)
      (finite.mono fun ω h => continuous_phase.continuousAt.tendsto.comp h.hasSum.tendsto_sum_nat)
  have expLim := Complex.continuous_exp.continuousAt.tendsto.comp cs.hasSum.tendsto_sum_nat
  simp only [finite_phase Xm ind c pieces] at lim
  exact tendsto_nhds_unique lim expLim

/-- The countable characteristic functional depends only on the
underlying intensity, not on its finite measurable partition. -/
theorem char_from_partition {A : Type*} [MeasurableSpace A] (m : Measure A)
    (s : ℕ → Set A) (sm : ∀ i, MeasurableSet (s i))
    (dis : Pairwise fun i j => Disjoint (s i) (s j))
    (covered : m.restrict (⋃ i, s i) = m)
    {g : A → ℝ} (integrable : Integrable (fun a => phase (g a) - 1) m)
    {X : ℕ → Ω → ℝ} (Xm : ∀ i, Measurable (X i)) (ind : iIndepFun X μ)
    (finite : ∀ᵐ ω ∂μ, Summable (fun n => X n ω))
    (pieces : ∀ i, (∫ ω, phase (X i ω) ∂μ) = Complex.exp (∫ a in s i, phase (g a) - 1 ∂m)) :
    (∫ ω, phase (∑' n, X n ω) ∂μ) = Complex.exp (∫ a, phase (g a) - 1 ∂m) := by
  let c i := ∫ a in s i, phase (g a) - 1 ∂m
  have cs : HasSum c (∫ a, phase (g a) - 1 ∂m) := by
    have h := hasSum_integral_iUnion sm dis (f := fun a => phase (g a) - 1)
      integrable.integrableOn
    rwa [covered] at h
  rw [← cs.tsum_eq]
  exact char_of_independent_pieces Xm ind finite c cs.summable pieces

end KiwiLean.R192.CountableMarkedCharacteristic
