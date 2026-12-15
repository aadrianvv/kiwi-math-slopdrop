import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# R192 §1: assembling independent Laplace exponents

Nonnegative jump pieces need not have integrable total jump size.
Finite independent products supply the Laplace transform; bounded
convergence then includes the possible infinite total, whose
exponential is zero. If the resulting stable transform tends to one
as the test parameter decreases to zero, the total is finite
almost surely.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace KiwiLean.R192.CountableLaplaceAssembly

/-- Interpret the exponential of the negative sum as zero in the
divergent case, rather than the default value of real infinite sums. -/
noncomputable def expNegSum (x : ℕ → ℝ) : ℝ := by
  classical
  exact if Summable x then Real.exp (-(∑' i, x i)) else 0

theorem tendsto_expNegSum (x : ℕ → ℝ) (nonnegative : ∀ i, 0 ≤ x i) :
    Tendsto (fun n => Real.exp (-(∑ i ∈ Finset.range n, x i))) atTop (𝓝 (expNegSum x)) := by
  classical
  by_cases sum : Summable x
  · rw [expNegSum, ite_eq_left sum]
    exact Real.continuous_exp.continuousAt.tendsto.comp sum.hasSum.tendsto_sum_nat.neg
  · rw [expNegSum, ite_eq_right sum]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg nonnegative).mp sum)

theorem expNegSum_mem_Icc (x : ℕ → ℝ) (nonnegative : ∀ i, 0 ≤ x i) :
    expNegSum x ∈ Icc (0 : ℝ) 1 := by
  classical
  by_cases sum : Summable x
  · rw [expNegSum, ite_eq_left sum]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (tsum_nonneg nonnegative))⟩
  · rw [expNegSum, ite_eq_right sum]
    exact ⟨le_rfl, zero_le_one⟩

private theorem expNegSum_pos_iff (x : ℕ → ℝ) : 0 < expNegSum x ↔ Summable x := by
  classical
  by_cases sum : Summable x
  · simp [expNegSum, sum, Real.exp_pos]
  · simp [expNegSum, sum]

theorem measurable_expNegSum {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (measurable : ∀ i, Measurable (X i)) (nonnegative : ∀ i ω, 0 ≤ X i ω) :
    Measurable (fun ω => expNegSum (fun i => X i ω)) :=
  measurable_of_tendsto_metrizable
    (fun n => Real.measurable_exp.comp (Finset.measurable_sum (Finset.range n) (fun i _ => measurable i)).neg)
    (tendsto_pi_nhds.mpr fun ω => tendsto_expNegSum (fun i => X i ω) (fun i => nonnegative i ω))

private theorem finite_laplace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (measurable : ∀ i, Measurable (X i)) (independent : iIndepFun X μ)
    (c : ℕ → ℝ) (piece : ∀ i, (∫ ω, Real.exp (-(X i ω)) ∂μ) = Real.exp (-(c i))) (n : ℕ) :
    (∫ ω, Real.exp (-(∑ i ∈ Finset.range n, X i ω)) ∂μ) =
      Real.exp (-(∑ i ∈ Finset.range n, c i)) := by
  let s := Finset.range n
  have named := (independent.restrict s).integral_fun_prod_comp
    (fun i => (measurable i.1).aemeasurable)
    (fun _ => (Real.measurable_exp.comp measurable_id.neg).aestronglyMeasurable)
  have named' : (∫ ω, ∏ i : s, Real.exp (-(X i.1 ω)) ∂μ) =
      ∏ i : s, ∫ ω, Real.exp (-(X i.1 ω)) ∂μ := by
    simpa only [Finset.restrict, Function.comp_apply, Pi.neg_apply, id_eq] using named
  calc
    _ = ∫ ω, ∏ i ∈ s, Real.exp (-(X i ω)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by
        change Real.exp (-(∑ i ∈ s, X i ω)) = _
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ = ∫ ω, ∏ i : s, Real.exp (-(X i.1 ω)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => (Finset.prod_coe_sort s (fun i => Real.exp (-(X i ω)))).symm
    _ = ∏ i : s, ∫ ω, Real.exp (-(X i.1 ω)) ∂μ := named'
    _ = ∏ i ∈ s, ∫ ω, Real.exp (-(X i ω)) ∂μ :=
      Finset.prod_coe_sort s (fun i => ∫ ω, Real.exp (-(X i ω)) ∂μ)
    _ = _ := by
      simp_rw [piece]
      rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-- The Laplace functional of the countable sum follows from its
independent finite pieces. No a.s. finiteness is assumed here. -/
theorem laplace_of_independent_pieces {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (measurable : ∀ i, Measurable (X i)) (nonnegative : ∀ i ω, 0 ≤ X i ω)
    (independent : iIndepFun X μ) (exponents : ℕ → ℝ) (sumExponents : Summable exponents)
    (piece : ∀ i, (∫ ω, Real.exp (-(X i ω)) ∂μ) = Real.exp (-(exponents i))) :
    (∫ ω, expNegSum (fun i => X i ω) ∂μ) = Real.exp (-(∑' i, exponents i)) := by
  have expected :=
    tendsto_integral_of_dominated_convergence
      (F := fun n ω => Real.exp (-(∑ i ∈ Finset.range n, X i ω)))
      (f := fun ω => expNegSum (fun i => X i ω)) (μ := μ) (fun _ => (1 : ℝ))
      (fun n => (Real.measurable_exp.comp
        (Finset.measurable_sum (Finset.range n) (fun i _ => measurable i)).neg).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact neg_nonpos.mpr (Finset.sum_nonneg (fun i _ => nonnegative i ω)))
      (ae_of_all _ fun ω => tendsto_expNegSum (fun i => X i ω) (fun i => nonnegative i ω))
  have known := Real.continuous_exp.continuousAt.tendsto.comp sumExponents.hasSum.tendsto_sum_nat.neg
  simp_rw [finite_laplace measurable independent exponents piece] at expected
  exact tendsto_nhds_unique expected known

private theorem expNegSum_mul_of_summable (x : ℕ → ℝ) {b : ℝ} (positive : 0 < b)
    (sum : Summable x) :
    expNegSum (fun i => b * x i) = Real.exp (-(b * (∑' i, x i))) := by
  classical
  rw [expNegSum, ite_eq_left ((summable_mul_left_iff positive.ne').mpr sum), tsum_mul_left]

private theorem expNegSum_mul_of_not_summable (x : ℕ → ℝ) {b : ℝ} (positive : 0 < b)
    (notSum : ¬ Summable x) : expNegSum (fun i => b * x i) = 0 := by
  classical
  rw [expNegSum, ite_eq_right (fun sum => notSum ((summable_mul_left_iff positive.ne').mp sum))]

/-- For a stable Laplace transform, letting its positive test
parameter decrease to zero proves a.s. finiteness of the actual sum. -/
theorem summable_ae_of_stable_laplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {α : ℝ}
    (hα : 0 < α) (measurable : ∀ i, Measurable (X i)) (nonnegative : ∀ i ω, 0 ≤ X i ω)
    (stable : ∀ b : ℝ, 0 < b →
      (∫ ω, expNegSum (fun i => b * X i ω) ∂μ) = Real.exp (-(b ^ α))) :
    ∀ᵐ ω ∂μ, Summable (fun i => X i ω) := by
  classical
  let totalFinite : Set Ω := {ω | Summable (fun i => X i ω)}
  have finiteMeasurable : MeasurableSet totalFinite := by
    have eq : totalFinite = {ω | 0 < expNegSum (fun i => X i ω)} :=
      Set.ext fun _ => (expNegSum_pos_iff _).symm
    rw [eq]
    exact measurableSet_lt measurable_const (measurable_expNegSum measurable nonnegative)
  let test (n : ℕ) : ℝ := 1 / (↑(n + 1) : ℝ)
  have testPositive (n : ℕ) : 0 < test n := by unfold test; positivity
  have testTends : Tendsto test atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  let weighted (n : ℕ) (ω : Ω) := expNegSum (fun i => test n * X i ω)
  have pointLimit (ω : Ω) : Tendsto (fun n => weighted n ω) atTop
      (𝓝 (totalFinite.indicator (fun _ => (1 : ℝ)) ω)) := by
    by_cases hs : ω ∈ totalFinite
    · rw [Set.indicator_of_mem hs]
      have posZero : Tendsto (fun n => test n * (∑' i, X i ω)) atTop (𝓝 0) := by
        simpa only [zero_mul] using testTends.mul_const (∑' i, X i ω)
      have t := Real.continuous_exp.continuousAt.tendsto.comp posZero.neg
      simpa only [neg_zero, Real.exp_zero, Function.comp_apply] using
        (t.congr fun n => (expNegSum_mul_of_summable (fun i => X i ω) (testPositive n) hs).symm)
    · rw [Set.indicator_of_notMem hs]
      have allZero (n : ℕ) : weighted n ω = 0 := by
        unfold weighted
        exact expNegSum_mul_of_not_summable _ (testPositive n) hs
      simpa only [allZero] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have converge := tendsto_integral_of_dominated_convergence (F := weighted)
    (f := totalFinite.indicator (fun _ => (1 : ℝ))) (μ := μ) (fun _ => (1 : ℝ))
    (fun n => (measurable_expNegSum (fun i => (measurable i).const_mul (test n))
      (fun i ω => mul_nonneg (testPositive n).le (nonnegative i ω))).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by
      have h := expNegSum_mem_Icc (fun i => test n * X i ω)
        (fun i => mul_nonneg (testPositive n).le (nonnegative i ω))
      simpa only [weighted, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
    (ae_of_all _ pointLimit)
  have expectedValue (n : ℕ) : (∫ ω, weighted n ω ∂μ) = Real.exp (-((test n) ^ α)) :=
    stable _ (testPositive n)
  simp only [expectedValue] at converge
  have powerTends := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp testTends
  have oneTends : Tendsto (fun n => Real.exp (-((test n) ^ α))) atTop (𝓝 1) := by
    simpa only [Real.zero_rpow hα.ne', neg_zero, Real.exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp powerTends.neg
  have mass : μ.real totalFinite = 1 :=
    (integral_indicator_one (μ := μ) finiteMeasurable).symm.trans (tendsto_nhds_unique converge oneTends)
  exact (mem_ae_iff_prob_eq_one finiteMeasurable).mpr ((ENNReal.toReal_eq_one_iff _).mp mass)

/-- Assembly of the stable scalar transform from actual independent
pieces once their exponents sum to the deterministic scalar identity.
The returned real sum is finite almost surely. -/
theorem stable_laplace_of_piece_exponents {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {α : ℝ}
    (hα : 0 < α) (measurable : ∀ i, Measurable (X i)) (nonnegative : ∀ i ω, 0 ≤ X i ω)
    (independent : iIndepFun X μ)
    (pieceExponents : ∀ b : ℝ, 0 < b → ∃ c : ℕ → ℝ, Summable c ∧ (∑' i, c i) = b ^ α ∧
      ∀ i, (∫ ω, Real.exp (-(b * X i ω)) ∂μ) = Real.exp (-(c i))) :
    (∀ᵐ ω ∂μ, Summable (fun i => X i ω)) ∧
      (∀ b : ℝ, 0 < b →
        (∫ ω, Real.exp (-(b * (∑' i, X i ω))) ∂μ) = Real.exp (-(b ^ α))) := by
  have laplace (b : ℝ) (hb : 0 < b) :
      (∫ ω, expNegSum (fun i => b * X i ω) ∂μ) = Real.exp (-(b ^ α)) := by
    obtain ⟨c, cSummable, cSum, hPieces⟩ := pieceExponents b hb
    rw [← cSum]
    exact laplace_of_independent_pieces (fun i => (measurable i).const_mul b)
      (fun i ω => mul_nonneg hb.le (nonnegative i ω))
      (independent.comp (fun _ x => b * x) (fun _ => measurable_const.mul measurable_id))
      c cSummable hPieces
  have finite := summable_ae_of_stable_laplace hα measurable nonnegative laplace
  refine ⟨finite, fun b hb => ?_⟩
  rw [← laplace b hb]
  apply integral_congr_ae
  filter_upwards [finite] with ω sum
  rw [expNegSum_mul_of_summable _ hb sum]

end KiwiLean.R192.CountableLaplaceAssembly
