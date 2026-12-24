import KiwiLean.S0012.SpineProbabilistic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exponential expectation bounds imply almost-sure exponential decay
via summable scaled costs, without constructing additional events. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem ae_exponential_from_mean (P : Measure Ω) (B : ℕ→Ω→ℝ≥0∞)
    (hB : ∀ n, Measurable (B n)) (C c : ℝ) (hC : 0≤C) (hc : 0<c)
    (hmean : ∀ n : ℕ, ∫⁻ ω,B n ω ∂P≤ENNReal.ofReal (C*Real.exp (-c*(n:ℝ)))) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,B n ω≤ENNReal.ofReal (Real.exp (-(c/2)*(n:ℝ))) := by
  let a (n : ℕ) := ENNReal.ofReal (Real.exp ((c/2)*(n:ℝ)))
  let F (n : ℕ) (ω : Ω) := a n*B n ω
  let r := ENNReal.ofReal (Real.exp (-(c/2)))
  have hr : r<1 := by
    unfold r
    rw [←ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr
      (Real.exp_lt_one_iff.mpr (by linarith))
  have hF (n : ℕ) : Measurable (F n) := measurable_const.mul (hB n)
  have hbound (n : ℕ) : ∫⁻ ω,F n ω ∂P≤ENNReal.ofReal C*r^n := by
    unfold F
    rw [lintegral_const_mul _ (hB n)]
    calc
      _ ≤ a n*ENNReal.ofReal (C*Real.exp (-c*(n:ℝ))) := mul_le_mul_right (hmean n) _
      _ = _ := by
        unfold a r
        rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),←ENNReal.ofReal_pow (Real.exp_nonneg _),
          ←Real.exp_nat_mul,←ENNReal.ofReal_mul hC]
        congr 1
        rw [←mul_assoc,mul_comm (Real.exp _) C,mul_assoc,←Real.exp_add]
        congr 2; ring
  have Hfin : ∫⁻ ω, ∑' n,F n ω ∂P ≠ ∞ := by
    rw [lintegral_tsum (fun n=>(hF n).aemeasurable)]
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hbound)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne')
  filter_upwards [ae_lt_top (Measurable.tsum hF) Hfin] with ω hω
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have H : ∀ᶠ n : ℕ in atTop,F n ω<1 := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ≥0∞)<1))
  filter_upwards [H] with n hn
  have hap : a n≠0 := by unfold a; exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have haf : a n≠∞ := ENNReal.ofReal_ne_top
  calc
    B n ω = (a n)⁻¹*F n ω := by unfold F; rw [←mul_assoc,ENNReal.inv_mul_cancel hap haf,one_mul]
    _ ≤ (a n)⁻¹*1 := mul_le_mul_right hn.le _
    _ = _ := by unfold a; rw [mul_one,←ENNReal.ofReal_inv_of_pos (Real.exp_pos _),←Real.exp_neg]; congr 2; ring

#print axioms ae_exponential_from_mean
end
end KiwiLean.S0012
