import KiwiLean.R007.RateScales
import KiwiLean.R007.LogCellRate

/-! # The accumulated coupling and chaining barriers fit in the Cameron–Martin envelope. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Rate
open MeasureTheory ProbabilityTheory Filter Real Gaussian SideCLT BlockFourier
open scoped ENNReal NNReal Classical Topology

theorem exp_decay {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => exp (-c*x)) atTop (𝓝 0) := by
  simpa only [Real.rpow_zero,one_mul] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc

theorem linear_decay (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => (a*x+1) * exp (-c*x)) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).const_mul a).add
    (exp_decay hc)
  simpa only [Real.rpow_one,mul_zero,zero_add,add_mul,one_mul,mul_assoc] using ht

theorem cubic_decay (a b d : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => (a*x+1)^2 * (d*(b*x+1)*exp (-c*x))) atTop (𝓝 0) := by
  have h := linear_decay a (show 0 < c/3 by positivity)
  have ht := ((h.mul h).mul (linear_decay b (show 0 < c/3 by positivity))).const_mul d
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards with x
  rw [show -c*x = -(c/3)*x + -(c/3)*x + -(c/3)*x by ring,exp_add,exp_add]
  ring

theorem slope_small (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, slope N (time m) ≤ 1/2 :=
  ((exp_decay (by positivity : 0 < (N:ℝ)/2+3/4)).comp time_large).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))

theorem barrier_small (N : ℕ) {b : ℝ} (hb : 0 < b) (he : b^2 = (2:ℝ)^(-(1:ℝ))) :
    ∀ᶠ m : ℕ in atTop,
      barrier (span N m) (2^m) (stop N m) (slope N (time m)) (width (time m)) +
        inset (time m) + (2/(1-b)+1)*width (time m)*b^m ≤ envelope (time m+N*time m) := by
  let a := (N:ℝ)+1
  have h1 := cubic_decay a 0 cost (by norm_num : (0:ℝ) < 1/4)
  have h2 := cubic_decay a ((N+2)/log 2) 4 (by norm_num : (0:ℝ) < 1/384)
  have h3 := cubic_decay a 0 1 (by norm_num : (0:ℝ) < 1/4)
  have h4 := cubic_decay a 0 (2/(1-b)+1) (by norm_num : (0:ℝ) < 191/384)
  have ht := (((h1.add h2).add h3).add h4).comp time_large
  simp only [zero_mul,zero_add,mul_one,one_mul,Function.comp_def] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (exp_pos (-1)))] with m hm
  have hp := time_nonneg m
  rw [barrier_eq,dyadic_rate hb he,width,inset,envelope,
    mul_assoc (2/(1-b)+1),←exp_add,show time m / 384 + -time m / 2 =
      -(191/384)*time m by ring,show -time m / 4 = -(1/4)*time m by ring,
    show time m + N*time m = a*time m by unfold a; ring,
    one_div ((a * time m + 1)^2),inv_mul_eq_div,le_div_iff₀' (by unfold a; positivity)]
  simpa only [mul_add] using hm

#print axioms barrier_small
end KiwiLean.R007.Switch.Low.Rate
