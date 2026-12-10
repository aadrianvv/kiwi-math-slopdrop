module

public import KiwiLean.Wave50_8Support.Wave50_8DivisorSum
public import KiwiLean.Wave50_8Support.Wave50_8LowNumerics
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open scoped Topology
open Filter Real
namespace KiwiLean.Wave50_8

theorem offList_eventually_below_one_over_n (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 48*C*(n:ℝ)^(-5/4:ℝ) ≤ 1/n := by
  have H := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have HH := H.const_mul (48*C)
  rw [mul_zero] at HH
  filter_upwards [HH.eventually_lt_const (show (0:ℝ)<1 by norm_num),
    eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hN : (0:ℝ)<n := by exact_mod_cast hn0
  have HE : (n:ℝ)^(-5/4:ℝ)*n = (n:ℝ)^(-(1/4):ℝ) := by
    calc
      _ = (n:ℝ)^(-5/4:ℝ)*(n:ℝ)^(1:ℝ) := by rw [rpow_one]
      _ = _ := by rw [← rpow_add hN]; norm_num
  apply (le_div_iff₀ hN).mpr
  rw [mul_assoc,HE]
  exact hn.le

#print axioms offList_eventually_below_one_over_n
end KiwiLean.Wave50_8
