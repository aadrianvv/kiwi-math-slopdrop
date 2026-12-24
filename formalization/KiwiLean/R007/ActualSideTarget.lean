import KiwiLean.R007.PhysicalSizeSaddle
import KiwiLean.R007.ActualSizeClock
/-! Remove all artificial feasibility and centering hypotheses at the
actual integer area. This is a fixed-Durfee-side local limit
ingredient, not the rare graphical probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset Set KiwiLean.R007.BlockFourier
open scoped Topology Interval

theorem macroscopic_side_of_loc (M:ℕ→ℝ) (P:∀n,0<M n) (large:Tendsto M atTop atTop)
    (d:ℕ→ℕ){u:ℝ}(U:Tendsto (fun n=>loc (M n) (d n)) atTop (𝓝 u)):
    Tendsto (fun n=>(d n:ℝ)/M n) atTop (𝓝 b):=by
  have H:=U.div_atTop (Real.tendsto_sqrt_atTop.comp large)
  have J:=(tendsto_const_nhds (x:=b)).add H
  rw [add_zero] at J
  apply J.congr';filter_upwards with n
  change b+(((d n:ℝ)-M n*b)/sqrt (M n))/sqrt (M n)=(d n:ℝ)/M n
  rw [div_div,←sq,Real.sq_sqrt (P n).le];field_simp [(P n).ne'];ring

theorem strict_square_gap : b^2<continuumArea b:=by
  have bp:0<b:=Real.log_pos (by norm_num)
  have J:IntervalIntegrable areaIntegrand volume 0 b:=by
    apply AntitoneOn.intervalIntegrable;rw [uIcc_of_le bp.le]
    exact areaIntegrand_anti.mono (fun _ hx=>hx.1)
  have K:=intervalIntegral.integral_mono_on (μ:=volume) bp.le (f:=fun _:ℝ=>areaIntegrand b)
    (g:=areaIntegrand) intervalIntegrable_const J (fun x hx=>areaIntegrand_anti hx.1 bp.le hx.2)
  have eb:exp b=2:=Real.exp_log (by norm_num)
  have eq:areaIntegrand b=b:=by rw [areaIntegrand,ite_eq_right bp.ne',eb];ring
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,eq] at K
  unfold continuumArea;nlinarith only [K,sq_pos_of_pos bp]

theorem actual_side_feasible (d:ℕ→ℕ){u:ℝ}
    (U:Tendsto (fun n=>loc (temperature n) (d n)) atTop (𝓝 u)):
    ∀ᶠn in atTop,(d n)^2≤n:=by
  have D:=macroscopic_side_of_loc temperature temperature_pos temperature_large d U
  have E:=(D.pow 2).eventually (gt_mem_nhds strict_square_gap)
  filter_upwards [E,eventually_ge_atTop 1] with n H hn
  change ((d n:ℝ)/temperature n)^2<continuumArea b at H
  rw [div_pow] at H
  have L:=(div_lt_iff₀ (sq_pos_of_pos (temperature_pos n))).mp H
  have A:=temperature_size n hn
  have Y:(d n:ℝ)^2≤(n:ℝ):=by nlinarith only [L,A,mul_comm (continuumArea b) (temperature n^2)]
  exact_mod_cast Y

def integerSurplus (n d:ℕ):ℕ:=n-d^2

theorem integer_side_center (N:ℕ→ℕ){u:ℝ}(hN:∀n,0<N n)
    (U:Tendsto (fun n=>loc (temperature n) (2*N n)) atTop (𝓝 u)):
    let M:=temperature
    let s:=fun n=>originalWingSd (M n) (temperature_pos n) (N n)
    let p:=fun (n:ℕ)(i:Fin (2*N n))=>geomSuccess (boltzTilt (M n) (temperature_pos n)) i.val
    Tendsto (fun n=>(2*chargeMean 1 (p n)-(integerSurplus n (2*N n):ℝ))/s n) atTop
      (𝓝 ((4*b)*u/sqrt (clock b))):=by
  intro M s p
  let d:=fun n=>2*N n
  have B:0<b:=Real.log_pos (by norm_num)
  have C:=positive_wing_scale M temperature_pos temperature_large N hN B
    (macroscopic_side_of_loc M temperature_pos temperature_large d U)
  have Z:=(actual_integer_saddle d U).neg.div C.2 C.1.ne'
  rw [neg_mul,neg_neg] at Z
  apply Z.congr'
  filter_upwards [actual_side_feasible d U] with n hn
  have t:=target_true (M n) (temperature_pos n) (d n)
  change targetArea (M n) (d n)=(d n:ℝ)^2+2*chargeMean 1 (p n) at t
  change (-(((n:ℝ)-targetArea (M n) (d n))/(M n*sqrt (M n)))) / (s n/(M n*sqrt (M n)))=_
  unfold integerSurplus
  rw [Nat.cast_sub hn,Nat.cast_pow,t,←neg_div,div_div_div_cancel_right₀ (mul_pos (temperature_pos n) (sqrt_pos.mpr (temperature_pos n))).ne'];ring

#print axioms actual_side_feasible
#print axioms integer_side_center
end KiwiLean.R007.SideCLT
