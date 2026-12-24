import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic

/-! K1613, §5. Continuous bounded-support replacements can be used to
push a weakly convergent law through a measurable unbounded functional,
provided their disagreement probabilities tend to zero uniformly. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem bounded_test_disagreement {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {f g : E→ℝ} (hf : Measurable f) (hg : Measurable g)
    (φ : BoundedContinuousFunction ℝ ℝ) :
    |(∫ x, φ (f x) ∂μ)-(∫ x, φ (g x) ∂μ)| ≤ 2*‖φ‖*μ.real {x | f x≠g x} := by
  let B := {x | f x≠g x}
  have mB : MeasurableSet B := (measurableSet_eq_fun hf hg).compl
  have i1 : Integrable (fun x => φ (f x)) μ :=
    Integrable.of_bound (φ.continuous.measurable.comp hf).aestronglyMeasurable ‖φ‖
      (Eventually.of_forall (fun _ => φ.norm_coe_le_norm _))
  have i2 : Integrable (fun x => φ (g x)) μ :=
    Integrable.of_bound (φ.continuous.measurable.comp hg).aestronglyMeasurable ‖φ‖
      (Eventually.of_forall (fun _ => φ.norm_coe_le_norm _))
  have iB : Integrable (B.indicator (fun _ => 2*‖φ‖)) μ := (integrable_const _).indicator mB
  have point (x : E) : |φ (f x)-φ (g x)|≤B.indicator (fun _ => 2*‖φ‖) x := by
    by_cases h : f x=g x
    · simp [B,h]
    · rw [indicator_of_mem (show x∈B from h)]
      have a := φ.norm_coe_le_norm (f x)
      have b := φ.norm_coe_le_norm (g x)
      rw [Real.norm_eq_abs] at a b
      linarith [abs_sub (φ (f x)) (φ (g x))]
  rw [←integral_sub i1 i2]
  calc
    _ ≤ ∫ x, |φ (f x)-φ (g x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, B.indicator (fun _ => 2*‖φ‖) x ∂μ := integral_mono (i1.sub i2).abs iB point
    _ = _ := by
      rw [integral_indicator mB,integral_const]
      simp only [measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]
      rfl

theorem weak_map_of_continuous_approximants {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : ℕ→ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (weak : Tendsto P atTop (𝓝 ν)) {f : E→ℝ} (hf : Measurable f)
    (g : ℕ→E→ℝ) (hg : ∀ k, Continuous (g k))
    (approx : ∀ ε>0, ∃ k, (∀ n, (P n:Measure E).real {x | f x≠g k x}≤ε) ∧
      (ν:Measure E).real {x | f x≠g k x}≤ε) :
    Tendsto (fun n => (P n).map f) atTop (𝓝 (ν.map f)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  simp only [ProbabilityMeasure.toMeasure_map,integral_map hf.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(8*(‖φ‖+1))
  have dp : 0<δ := by dsimp [δ]; positivity
  obtain ⟨k,hk,hν⟩ := approx δ dp
  have small : 2*‖φ‖*δ≤ε/4 := by
    dsimp [δ]
    have hp : 0<8*(‖φ‖+1) := by positivity
    apply (le_div_iff₀ (show (0:ℝ)<4 by norm_num)).mpr
    have H := (div_mul_cancel₀ ε hp.ne')
    have H' : (2*‖φ‖*(ε/(8*(‖φ‖+1))))*4≤ε := by
      calc
        _ ≤ (ε/(8*(‖φ‖+1)))*(8*(‖φ‖+1)) := by
          have he : 8*‖φ‖≤8*(‖φ‖+1) := by linarith
          nlinarith [mul_le_mul_of_nonneg_left he (div_nonneg hε.le hp.le)]
        _ = _ := H
    exact H'
  have conv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    ((ProbabilityMeasure.continuous_map (hg k)).tendsto ν |>.comp weak)) φ
  simp only [Function.comp_apply,ProbabilityMeasure.toMeasure_map,integral_map (hg k).measurable.aemeasurable
    φ.continuous.measurable.aestronglyMeasurable] at conv
  filter_upwards [Metric.tendsto_nhds.mp conv (ε/2) (half_pos hε)] with n hn
  have hb₁ := (bounded_test_disagreement (P n:Measure E) hf (hg k).measurable φ).trans
    ((mul_le_mul_of_nonneg_left (hk n) (by positivity)).trans small)
  have hb₂ := (bounded_test_disagreement (ν:Measure E) hf (hg k).measurable φ).trans
    ((mul_le_mul_of_nonneg_left hν (by positivity)).trans small)
  rw [Real.dist_eq] at hn ⊢
  let a := ∫ x, φ (f x) ∂(P n:Measure E)
  let b := ∫ x, φ (g k x) ∂(P n:Measure E)
  let c := ∫ x, φ (g k x) ∂(ν:Measure E)
  let d := ∫ x, φ (f x) ∂(ν:Measure E)
  change |a-d|<ε
  have H : a-d=(a-b)+(b-c)-(d-c) := by ring
  rw [H]
  calc
    _ ≤ |(a-b)+(b-c)|+|d-c| := abs_sub ..
    _ ≤ |a-b|+|b-c|+|d-c| := add_le_add_left (abs_add_le ..) _
    _ < ε := by
      change |a-b|≤ε/4 at hb₁
      change |d-c|≤ε/4 at hb₂
      change |b-c|<ε/2 at hn
      linarith

#print axioms weak_map_of_continuous_approximants
end KiwiLean.R404.Shape
end
