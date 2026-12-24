module

public import KiwiLean.P5a.VarianceSum
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integration of the successful-prefix error estimate -/

@[expose] public section
namespace KiwiLean.P5a.Query
open MeasureTheory Finset Real

/-- Integrate a pathwise bound with endpoint errors and a separate charge
on the failure set. The endpoint random variables already contain the
success indicator, so their moment estimates are unconditional. -/
theorem integrate_endpoint_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {a m D T C B : ℝ} {G : Set Ω}
    {Y : Ω → ℝ} {E : ℕ → Ω → ℝ}
    (hk : 0 < k) (ha : 1 ≤ a) (hm : m = D * k * a) (hD : 0 ≤ D)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hG : MeasurableSet G)
    (hY : Measurable Y) (hn : ∀ ω, 0 ≤ Y ω)
    (hp : ∀ ω, Y ω ≤ B + 36 / a ^ 2 *
      (∑ i ∈ range k, E i ω / ((k : ℝ) - i) ^ 2) / k + Gᶜ.indicator (fun _ => D ^ 2) ω)
    (he : ∀ i < k, Integrable (E i) μ ∧ (∫ ω, E i ω ∂μ) ≤
      C * ((k : ℝ) ^ 2 + m * a * ((k : ℝ) - i) * T + a ^ 2 * T ^ 2)) :
    Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤
      B + 36 * C * ((k : ℝ) ^ 2 + D * T * (1 + log k) + T ^ 2) + D ^ 2 * μ.real Gᶜ := by
  have h₁ (i : ℕ) (hi : i ∈ range k) :
      Integrable (fun ω => E i ω / ((k : ℝ) - i) ^ 2) μ :=
    (he i (mem_range.mp hi)).1.div_const _
  have h₂ := ((integrable_finsetSum (range k) h₁).const_mul (36 / a ^ 2)).div_const (k : ℝ)
  have h₃ := (integrable_const (μ := μ) B).add h₂
  have h₄ := (integrable_const (μ := μ) (D ^ 2)).indicator hG.compl
  have hyi : Integrable Y μ := (h₃.add h₄).mono' hY.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hn ω)]
      exact hp ω)
  refine ⟨hyi, (integral_mono hyi (h₃.add h₄) hp).trans ?_⟩
  rw [integral_add' h₃ h₄, integral_indicator_const _ hG.compl, smul_eq_mul, mul_comm _ (D ^ 2),
    integral_add' (integrable_const _) h₂, integral_const, probReal_univ, one_smul,
    integral_div, integral_const_mul, integral_finsetSum _ h₁]
  simp_rw [integral_div]
  exact add_le_add_left (add_le_add_right
    (weighted_endpoint_sum hk ha hm hD hT hC fun i hi => (he i hi).2) _) _

end KiwiLean.P5a.Query
