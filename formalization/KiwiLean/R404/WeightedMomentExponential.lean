import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-! A factorial bound of the form supplied by (7) gives an actual
uniform exponential moment for the laws weighted by the volume. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Classical Real BigOperators Topology

namespace KiwiLean.R404

structure FactorialMomentBudget (μ : Measure ℝ) (C : ℝ) : Prop where
  nonnegative : ∀ᵐ x ∂μ, 0 ≤ x
  integrable_pow (n : ℕ) : Integrable (fun x : ℝ => x^n) μ
  moment_le (n : ℕ) : (∫ x, x^n ∂μ) ≤ C^(n+1)*((n+1).factorial:ℝ)

def factorialRate (C : ℝ) : ℝ := 1/(4*C)

theorem factorialRate_pos {C : ℝ} (hC : 0 < C) : 0 < factorialRate C := by
  unfold factorialRate
  positivity

private theorem factorialTerm_le {C : ℝ} (hC : 0 < C) (n : ℕ) :
    (factorialRate C)^n/(n.factorial:ℝ)*(C^(n+1)*((n+1).factorial:ℝ)) ≤ C*(1/2:ℝ)^n := by
  let b := factorialRate C
  have hb : 0 < b := factorialRate_pos hC
  have hn : (0:ℝ) < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have hBC : b*C = 1/4 := by dsimp [b,factorialRate]; field_simp [hC.ne']
  have hN : (n:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast Nat.succ_le_of_lt ((Nat.lt_two_pow_self (n := n)))
  change b^n/(n.factorial:ℝ)*(C^(n+1)*((n+1).factorial:ℝ)) ≤ _
  calc
    _ = C*(b*C)^n*((n:ℝ)+1) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ C,mul_pow]
      field_simp [hn.ne']
    _ ≤ C*(b*C)^n*(2:ℝ)^n := mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by rw [mul_assoc,← mul_pow,hBC]; norm_num

theorem FactorialMomentBudget.lintegral_exp_le {μ : Measure ℝ} {C : ℝ}
    (h : FactorialMomentBudget μ C) (hC : 0 < C) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (factorialRate C*x)) ∂μ) ≤ ENNReal.ofReal (2*C) := by
  let b := factorialRate C
  let F (n : ℕ) (x : ℝ) : ℝ := (b*x)^n/(n.factorial:ℝ)
  have hb : 0 < b := factorialRate_pos hC
  have hExp (x : ℝ) (hx : 0 ≤ x) :
      ENNReal.ofReal (Real.exp (b*x)) = ∑' n, ENNReal.ofReal (F n x) := by
    have H : HasSum (fun n => F n x) (Real.exp (b*x)) := by
      simpa only [F,← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (b*x)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp [F]; positivity) H.summable,H.tsum_eq]
  have hInt (n : ℕ) : Integrable (F n) μ := by
    have H : F n = fun x => (b^n/(n.factorial:ℝ))*x^n := by
      funext x
      dsimp [F]
      rw [mul_pow]
      ring
    rw [H]
    exact (h.integrable_pow n).const_mul _
  have hMeas (n : ℕ) : Measurable (F n) := by dsimp [F]; fun_prop
  have hIntEq (n : ℕ) :
      (∫ x, F n x ∂μ) = (b^n/(n.factorial:ℝ))*(∫ x, x^n ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp [F]
    rw [mul_pow]
    ring
  have hTerm (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (F n x) ∂μ) ≤ ENNReal.ofReal (C*(1/2:ℝ)^n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt n)
      (h.nonnegative.mono (fun x hx => by dsimp [F]; positivity)),hIntEq]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (h.moment_le n) (by positivity)).trans
      (factorialTerm_le hC n))
  calc
    _ = ∫⁻ x, ∑' n, ENNReal.ofReal (F n x) ∂μ := lintegral_congr_ae (h.nonnegative.mono hExp)
    _ = ∑' n, ∫⁻ x, ENNReal.ofReal (F n x) ∂μ :=
      lintegral_tsum (fun n => (hMeas n).ennreal_ofReal.aemeasurable)
    _ ≤ ∑' n, ENNReal.ofReal (C*(1/2:ℝ)^n) := ENNReal.tsum_le_tsum hTerm
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C),
        tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
      norm_num [mul_comm]

theorem FactorialMomentBudget.integrable_exp {μ : Measure ℝ} {C : ℝ}
    (h : FactorialMomentBudget μ C) (hC : 0 < C) :
    Integrable (fun x => Real.exp (factorialRate C*x)) μ := by
  refine ⟨(by fun_prop : Measurable (fun x : ℝ => Real.exp (factorialRate C*x))).aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr
  exact (h.lintegral_exp_le hC).trans_lt ENNReal.ofReal_lt_top

#print axioms FactorialMomentBudget.lintegral_exp_le

end KiwiLean.R404

