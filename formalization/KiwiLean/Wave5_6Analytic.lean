import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic

/-! Wave 5.6: transfer a coefficient-growth obstruction for an actual
analytic germ to the impossibility of an entire continuation. -/
namespace KiwiLean.Wave5_6Analytic
open scoped ENNReal

theorem entire_coefficients_summable (a : ℕ → ℝ) (f : ℂ → ℂ)
    (series : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (fun n => (a n:ℂ))) 0)
    (entire : Differentiable ℂ f) (z : ℝ) :
    Summable (fun n => a n*z^n) := by
  have E := entire.hasFPowerSeriesOnBall 0 (R:=1) (by norm_num)
  have he := E.hasFPowerSeriesAt.eq_formalMultilinearSeries series
  rw [he] at E
  have hz : (z:ℂ) ∈ Metric.eball (0:ℂ) ∞ := by
    rw [Metric.mem_eball]
    exact edist_lt_top _ _
  have H := (E.hasSum_sub hz).summable
  simp only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at H
  have h := H.map Complex.reCLM Complex.reCLM.continuous
  simpa only [Function.comp_def, Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul,Complex.ofReal_re] using h

theorem not_entire_of_divergent_coefficients (a : ℕ → ℝ) (f : ℂ → ℂ) (z : ℝ)
    (series : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (fun n => (a n:ℂ))) 0)
    (grow : ¬ Summable (fun n => a n*z^n)) : ¬ Differentiable ℂ f :=
  fun entire => grow (entire_coefficients_summable a f series entire z)

theorem not_summable_of_geometric_subsequence (a : ℕ → ℝ) (b z : ℝ) (hb : 0 < b) (hz : b ≤ z)
    (q r : ℕ) (hq : 0 < q)
    (growth : ∀ l > 0, (1/b)^(q*l+r) ≤ |a (q*l+r)|) :
    ¬ Summable (fun n => a n*z^n) := by
  have zp : 0 < z := hb.trans_le hz
  intro hs
  have ht := hs.tendsto_atTop_zero.abs
  have he : ∀ᶠ n in Filter.atTop, |a n*z^n| < 1 :=
    (tendsto_order.mp ht).2 1 (by norm_num)
  rw [Filter.eventually_atTop] at he
  obtain ⟨N,hN⟩ := he
  let l := N+1
  let n := q*l+r
  have hn : N ≤ n := by
    have hq' : 1 ≤ q := hq
    have H := Nat.mul_le_mul_right l hq'
    have H' : l ≤ q*l := by simpa only [one_mul] using H
    exact (Nat.le_succ N).trans (H'.trans (Nat.le_add_right _ r))
  have H := hN n hn
  rw [abs_mul,abs_of_nonneg (show 0 ≤ z^n by positivity)] at H
  have W : (1:ℝ) ≤ (z/b)^n := one_le_pow₀ (by
    apply (le_div_iff₀ hb).mpr
    simpa only [one_mul] using hz)
  have hmul := mul_le_mul_of_nonneg_right (growth l (by dsimp [l]; omega))
    (show 0 ≤ z^n by positivity)
  rw [← mul_pow,one_div,mul_comm b⁻¹,← div_eq_mul_inv] at hmul
  exact (not_lt_of_ge (W.trans hmul)) H

#print axioms entire_coefficients_summable
#print axioms not_summable_of_geometric_subsequence
end KiwiLean.Wave5_6Analytic
