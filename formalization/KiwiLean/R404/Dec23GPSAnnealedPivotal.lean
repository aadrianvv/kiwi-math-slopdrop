import KiwiLean.R404.Dec23GPSUniformPoisson
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Conditional independent marking over an arbitrary random pivotal environment.
The intensity need converge only in law (no coupling, no uniform moment bound).
In bounded windows use all possible sites, putting test zero at nonpivotal sites.
The result is the Cox-process Laplace formula averaged over the limiting intensity.
This is a Laplace-functional transfer, not by itself the GPS network theorem. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators BoundedContinuousFunction
namespace KiwiLean.R404.GPSPoisson

def intensity {ι : Type*} (S : Finset ι) (p : Icc (0:ℝ) 1) (f : ι → ℝ) : ℝ :=
  (p:ℝ) * ∑ i ∈ S, (1-Real.exp (-f i))

def poissonTest : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
  (fun t : ℝ => Real.exp (-max 0 t)) (by fun_prop) 1 (fun t => by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _)))

theorem markedLaplace_mem {ι : Type*} (S : Finset ι) (p : Icc (0:ℝ) 1) {f : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) : markedLaplace S p f ∈ Icc (0:ℝ) 1 := by
  rw [markedLaplace_eq]
  have C (i) (hi : i ∈ S) : (1-(p:ℝ)*(1-Real.exp (-f i))) ∈ Icc (0:ℝ) 1 := by
    have le := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf i hi))
    have pos := Real.exp_pos (-f i)
    refine ⟨sub_nonneg.mpr ?_, sub_le_self _ (mul_nonneg p.property.1 (sub_nonneg.mpr le))⟩
    exact (mul_le_of_le_one_right p.property.1 (by linarith)).trans p.property.2
  exact ⟨Finset.prod_nonneg (fun i hi => (C i hi).1),
    Finset.prod_le_one₀ (fun i hi => (C i hi).1) (fun i hi => (C i hi).2)⟩

/-- Mesh laws (and hence their critical configurations) need not be coupled.
Only the law of the unmarked, weighted intensity is a convergence input.
For every bounded nonnegative spatial test it yields the actual marked integral. -/
theorem annealed_pivotal_laplace {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : ℕ → ProbabilityMeasure Ω) (S : ℕ → Finset ι) (p : ℕ → Icc (0:ℝ) 1)
    (p0 : Tendsto (fun n => (p n:ℝ)) atTop (𝓝 0)) (f : ℕ → Ω → ι → ℝ)
    (mf : ∀ n i, Measurable (fun ω => f n ω i))
    (hf : ∀ n ω i, i ∈ S n → 0 ≤ f n ω i)
    (v : ℕ → ProbabilityMeasure ℝ) (limit : ProbabilityMeasure ℝ)
    (scaled : ∀ n, MeasurePreserving (fun ω => intensity (S n) (p n) (f n ω))
      (μ n : Measure Ω) (v n : Measure ℝ))
    (weak : Tendsto v atTop (𝓝 limit)) :
    Tendsto (fun n => ∫ ω, markedLaplace (S n) (p n) (f n ω) ∂(μ n : Measure Ω)) atTop
      (𝓝 (∫ x, poissonTest x ∂(limit : Measure ℝ))) := by
  let A (n : ℕ) (ω : Ω) := intensity (S n) (p n) (f n ω)
  let L (n : ℕ) (ω : Ω) := markedLaplace (S n) (p n) (f n ω)
  have nonneg (n) (ω) : 0 ≤ A n ω := mul_nonneg (p n).property.1 (Finset.sum_nonneg
    (fun i hi => sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf n ω i hi)))))
  have E (n) : (∫ ω, poissonTest (A n ω) ∂(μ n : Measure Ω)) = ∫ x, poissonTest x ∂(v n : Measure ℝ) := by
    rw [← (scaled n).map_eq, integral_map (scaled n).measurable.aemeasurable poissonTest.continuous.aestronglyMeasurable]
  have bdd (n) (ω) : ‖L n ω‖ ≤ 1 := by
    have h := markedLaplace_mem (S n) (p n) (hf n ω)
    exact (abs_of_nonneg h.1).trans_le h.2
  have intL (n) : Integrable (L n) (μ n : Measure Ω) := by
    apply (integrable_const 1).mono' _ (Eventually.of_forall (bdd n))
    have hme : Measurable (L n) := by
      simp only [L, markedLaplace_eq]
      exact Finset.measurable_fun_prod _ (fun i _ =>
        measurable_const.sub (measurable_const.mul (measurable_const.sub ((mf n i).neg.exp))))
    exact hme.aestronglyMeasurable
  have intE (n) : Integrable (fun ω => poissonTest (A n ω)) (μ n : Measure Ω) := by
    exact ((scaled n).integrable_comp (by fun_prop)).mpr (poissonTest.integrable (μ:=(v n : Measure ℝ)))
  have small := p0.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num))
  have vanish : Tendsto (fun n => (∫ ω, L n ω ∂(μ n : Measure Ω)) -
      (∫ ω, poissonTest (A n ω) ∂(μ n : Measure Ω))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _
      (show Tendsto (fun n => 2*(p n:ℝ)) atTop (𝓝 0) by simpa using p0.const_mul 2)
    filter_upwards [small] with n hn
    rw [← integral_sub (intL n) (intE n)]
    have h (ω : Ω) : ‖L n ω - poissonTest (A n ω)‖ ≤ 2*(p n:ℝ) := by
      change |L n ω - Real.exp (-max 0 (A n ω))| ≤ _
      rw [max_eq_right (nonneg n ω)]
      exact markedLaplace_uniform _ _ _ hn.le (hf n ω)
    simpa using norm_integral_le_of_norm_le_const (μ:=(μ n:Measure Ω)) (Eventually.of_forall h)
  have conv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak poissonTest
  simp_rw [← E] at conv
  simpa only [sub_add_cancel,zero_add] using vanish.add conv

#print axioms annealed_pivotal_laplace
end KiwiLean.R404.GPSPoisson
