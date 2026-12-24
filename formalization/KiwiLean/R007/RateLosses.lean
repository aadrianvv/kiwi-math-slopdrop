import KiwiLean.R007.RateBarrier

/-! # The exceptional probabilities are negligible at any required exponential rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Rate
open MeasureTheory ProbabilityTheory Filter Real Gaussian SideCLT BlockFourier BlockApprox
open scoped ENNReal NNReal Classical Topology

def Negligible (D : ℝ) (U : ℕ → ℝ) :=
  Tendsto (fun m => exp (D*time m) * U m) atTop (𝓝 0)

theorem Negligible.add {D : ℝ} {U V : ℕ → ℝ} (h : Negligible D U) (g : Negligible D V) :
    Negligible D (fun m => U m + V m) := by
  unfold Negligible at *
  simpa only [zero_add,mul_add] using h.add g

theorem plain {D E : ℝ} (h : D < E) (B : ℝ) :
    Negligible D (fun m => B*exp (-(E*time m))) := by
  have ht := ((exp_decay (sub_pos.mpr h)).comp time_large).const_mul B
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with m
  rw [mul_left_comm (exp _) B,←exp_add]
  simp only [Function.comp_apply]
  ring_nf

theorem double_exp (D : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m => exp (D*time m)*exp (-a*exp (time m/2))) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*D) a ha).comp
    (Real.tendsto_exp_atTop.comp (time_large.atTop_div_const (by norm_num : (0:ℝ) < 2)))
  apply ht.congr'
  filter_upwards with m
  simp only [Function.comp_apply,←exp_mul]
  ring_nf

theorem slope_loss (D : ℝ) (N : ℕ) :
    Negligible D (fun m => exp (-(slope N (time m)^2*2^span N m))) := by
  unfold Negligible
  simpa only [slope_exp,neg_mul,one_mul] using double_exp D zero_lt_one

theorem cell_loss (D : ℝ) (N : ℕ) :
    Negligible D (fun m => ((stop N m:ℝ)+1) *
      exp (-(inset (time m)^2/(2*ratio (2^m) (stop N m) (2^span N m))))) := by
  have ht := (double_exp (D+((N:ℝ)+1)) (by norm_num : (0:ℝ) < 1/6)).add
    (double_exp D (by norm_num : (0:ℝ) < 1/6))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with m
  rw [stop_eq,error_exp,add_mul D,exp_add]
  ring

theorem coupling_loss {D : ℝ} {p : ℕ} (h : D < (p:ℝ)/384) (N : ℕ) :
    Negligible D (fun m => couplingCost (span N m) p (width (time m))) := by
  have ht := ((linear_decay (((N:ℝ)+2)/log 2) (sub_pos.mpr h)).comp time_large).const_mul
    (2*slabC p)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with m
  simp only [Function.comp_apply,couplingCost,span_real,width,←exp_nat_mul,div_eq_mul_inv,←exp_neg]
  rw [show -(↑p * (384:ℝ)⁻¹ - D)*time m = D*time m + -(↑p*(time m*384⁻¹)) by ring,
    exp_add]
  ring

theorem mesh_loss {D : ℝ} {q : ℕ} {N : ℕ} (h : D + ((N:ℝ)+1) < (q:ℝ)/384)
    (b : ℝ) :
    Negligible D (fun m => ((2*stop N m+1:ℝ)*KiwiLean.P4b.Dyadic.moment q /
      (1-2*b^q)) / width (time m)^q) := by
  let C := KiwiLean.P4b.Dyadic.moment q / (1-2*b^q)
  have ht := (((exp_decay (sub_pos.mpr h)).comp time_large).const_mul (2*C)).add
    (((exp_decay (sub_pos.mpr (by linarith : D < (q:ℝ)/384))).comp time_large).const_mul C)
  rw [mul_zero,mul_zero,zero_add] at ht
  apply ht.congr'
  filter_upwards with m
  simp only [Function.comp_apply,stop_eq,width,←exp_nat_mul]
  rw [show -(q/384 - (D + ((N:ℝ)+1)))*time m =
        D*time m + ((N:ℝ)+1)*time m + -(q*(time m/384)) by ring,
    show -(q/384 - D)*time m = D*time m + -(q*(time m/384)) by ring]
  simp only [exp_add,exp_neg,C]
  ring

#print axioms mesh_loss
#print axioms cell_loss
end KiwiLean.R007.Switch.Low.Rate
