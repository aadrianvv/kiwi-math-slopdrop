import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic

/-! K1613 Section 5: weak convergence plus a uniform higher moment
controls every continuous nonnegative moment test. A finite second
moment bound for the test gives an explicit uniform truncation error;
radius-exponential tails will supply such bounds separately. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory
open scoped ENNReal Topology

private def truncatedTest (g : ℝ → ℝ) (hg : Continuous g) (nonneg : ∀ x, 0≤g x)
    (M : ℝ) (hM : 0≤M) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (g x) M)
    (hg.min continuous_const) M
    (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (le_min (nonneg x) hM)]; exact min_le_right _ _)

private theorem truncate_error (g : ℝ → ℝ) (hg : Continuous g) (nonneg : ∀ x, 0≤g x)
    (M C : ℝ) (hM : 0<M) (ν : ProbabilityMeasure ℝ)
    (h2 : Integrable (fun x => (g x)^2) (ν:Measure ℝ))
    (hC : (∫ x, (g x)^2 ∂(ν:Measure ℝ))≤C) :
    |(∫ x, g x ∂(ν:Measure ℝ))-(∫ x, truncatedTest g hg nonneg M hM.le x ∂(ν:Measure ℝ))|≤C/M := by
  let μ : Measure ℝ := ν
  let f := truncatedTest g hg nonneg M hM.le
  have gi : Integrable g μ := ((memLp_two_iff_integrable_sq hg.measurable.aestronglyMeasurable).mpr h2).integrable (by norm_num)
  have fi : Integrable f μ := BoundedContinuousFunction.integrable μ f
  have point (x : ℝ) : 0≤g x-f x ∧ g x-f x ≤ (g x)^2/M := by
    change 0≤g x-min (g x) M ∧ g x-min (g x) M≤(g x)^2/M
    constructor
    · exact sub_nonneg.mpr (min_le_left _ _)
    · by_cases h : g x≤M
      · rw [min_eq_left h,sub_self]; positivity
      · rw [min_eq_right (le_of_not_ge h)]
        have hh : g x*M ≤ (g x)^2 := by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (nonneg x)]
        apply (le_div_iff₀ hM).mpr
        nlinarith [sq_nonneg M]
  rw [←integral_sub gi fi,abs_of_nonneg (integral_nonneg (fun x => (point x).1))]
  calc
    _ ≤ ∫ x, (g x)^2/M ∂μ := integral_mono (gi.sub fi) (h2.div_const M) (fun x => (point x).2)
    _ = (∫ x, (g x)^2 ∂μ)/M := integral_div M _
    _ ≤ C/M := div_le_div_of_nonneg_right hC hM.le

theorem weak_moment_transfer {P : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (weak : Tendsto P atTop (𝓝 ν)) (g : ℝ → ℝ) (hg : Continuous g) (nonneg : ∀ x, 0≤g x)
    {C : ℝ} (hC : 0≤C)
    (mom : ∀ n, Integrable (fun x => (g x)^2) (P n:Measure ℝ) ∧
      (∫ x, (g x)^2 ∂(P n:Measure ℝ))≤C)
    (momν : Integrable (fun x => (g x)^2) (ν:Measure ℝ) ∧
      (∫ x, (g x)^2 ∂(ν:Measure ℝ))≤C) :
    Tendsto (fun n => ∫ x, g x ∂(P n:Measure ℝ)) atTop (𝓝 (∫ x, g x ∂(ν:Measure ℝ))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := 1+4*C/ε
  have hM : 0<M := by positivity
  have small : C/M<ε/4 := by
    apply (div_lt_iff₀ hM).mpr
    have H : ε/4*M=ε/4+C := by dsimp [M]; field_simp [hε.ne']
    rw [H]; linarith
  let f := truncatedTest g hg nonneg M hM.le
  have conv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak) f
  filter_upwards [Metric.tendsto_nhds.mp conv (ε/2) (half_pos hε)] with n hn
  have h₁ := truncate_error g hg nonneg M C hM (P n) (mom n).1 (mom n).2
  have h₂ := truncate_error g hg nonneg M C hM ν momν.1 momν.2
  rw [Real.dist_eq] at hn ⊢
  let a := ∫ x, g x ∂(P n:Measure ℝ)
  let b := ∫ x, f x ∂(P n:Measure ℝ)
  let c := ∫ x, f x ∂(ν:Measure ℝ)
  let d := ∫ x, g x ∂(ν:Measure ℝ)
  change |a-d|<ε
  have H : a-d=(a-b)+(b-c)-(d-c) := by ring
  rw [H]
  calc
    _ ≤ |(a-b)+(b-c)| + |d-c| := abs_sub _ _
    _ ≤ |a-b|+|b-c|+|d-c| := add_le_add_left (abs_add_le ..) _
    _ < ε := by
      change |a-b|≤C/M at h₁
      change |d-c|≤C/M at h₂
      change |b-c|<ε/2 at hn
      linarith

#print axioms weak_moment_transfer
end KiwiLean.R404.Shape
end
