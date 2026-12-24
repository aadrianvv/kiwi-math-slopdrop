import KiwiLean.R007.PhysicalAreaRiemann
import KiwiLean.R007.DurfeeCompactProfile
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! The exact integer size selects its own Boltzmann temperature. A
square-root motion u of the observed Durfee side then shifts the target
of the *unconditioned* terminal lattice price by −4(log 2)u.
No evaluation of the dilogarithm or asymptotic for partitions is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped Topology Interval

theorem continuum_area_at_center_pos : 0<continuumArea b:=by
  have B:0<b:=Real.log_pos (by norm_num)
  have I:0≤∫z in 0..b,areaIntegrand z:=intervalIntegral.integral_nonneg B.le (fun x hx=>areaIntegrand_nonneg hx.1)
  unfold continuumArea
  nlinarith only [sq_pos_of_pos B,I]

theorem continuum_area_derivative : HasDerivAt continuumArea (4*b) b:=by
  have B:0<b:=Real.log_pos (by norm_num)
  have D:exp b=2:=Real.exp_log (by norm_num)
  have C:ContinuousAt areaIntegrand b:=by
    apply (continuousAt_congr (g:=fun x:ℝ=>x/(exp x-1)) _).mpr
    · exact continuousAt_id.div (Real.continuous_exp.continuousAt.sub continuousAt_const) (by rw [D];norm_num)
    · filter_upwards [eventually_ne_nhds B.ne'] with x hx
      simp only [areaIntegrand,ite_eq_right hx]
  have F:Measurable areaIntegrand:=by
    exact Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const
      (measurable_id.div (Real.continuous_exp.measurable.sub measurable_const))
  have ant:AntitoneOn areaIntegrand (uIcc 0 b):=by
    rw [Set.uIcc_of_le B.le]
    exact areaIntegrand_anti.mono (fun _ hx=>hx.1)
  have I:=intervalIntegral.integral_hasDerivAt_right ant.intervalIntegrable F.stronglyMeasurable.stronglyMeasurableAtFilter C
  have K:=((hasDerivAt_id b).pow 2).add (I.const_mul 2)
  have X:areaIntegrand b=b:=by simp only [areaIntegrand,ite_eq_right B.ne',D];ring
  convert K using 1 <;> first | rfl | (rw [X];norm_num;ring)

def areaSecant:ℝ→ℝ:=Function.update (fun x:ℝ=>(continuumArea x-continuumArea b)/(x-b)) b (4*b)
theorem secant_smear (x:ℝ):continuumArea x-continuumArea b=(x-b)*areaSecant x:=by
  by_cases h:x=b
  · simp [h]
  · rw [areaSecant,Function.update_of_ne h];field_simp [sub_ne_zero.mpr h]

theorem physical_saddle_shift (M:ℕ→ℝ)(P:∀n,0<M n)(large:Tendsto M atTop atTop)
    (d:ℕ→ℕ){u:ℝ}(U:Tendsto (fun n=>loc (M n) (d n)) atTop (𝓝 u)):
    Tendsto (fun n=>((M n)^2*continuumArea b-targetArea (M n) (d n))/(M n*sqrt (M n)))
      atTop (𝓝 (-(4*b)*u)):=by
  let s n:=sqrt (M n)
  let x n:=(d n:ℝ)/M n
  let v n:=loc (M n) (d n)
  have s0(n):0<s n:=Real.sqrt_pos.mpr (P n)
  have st:Tendsto s atTop atTop:=Real.tendsto_sqrt_atTop.comp large
  have X(n):x n-b=v n/s n:=by
    dsimp only [x,v,loc,s]
    rw [div_div,←sq,Real.sq_sqrt (P n).le]
    field_simp [(P n).ne']
  have xt:Tendsto x atTop (𝓝 b):= by
    have H:=U.div_atTop st
    have J:= (tendsto_const_nhds (x:=b)).add H
    rw [add_zero] at J
    apply J.congr';filter_upwards with n
    change b+v n/s n=x n;linarith only [X n]
  have A:Tendsto (fun n=>areaSecant (x n)) atTop (𝓝 (4*b)):=by
    simpa only [areaSecant,Function.update_self,Function.comp_def] using continuum_area_derivative.continuousAt_div.tendsto.comp xt
  let E n:=((M n)^2*continuumArea (x n)-targetArea (M n) (d n))/(M n*s n)
  have E0:Tendsto E atTop (𝓝 0):=by
    have D:Tendsto (fun n=>(2:ℝ)/s n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop st
    apply squeeze_zero _ _ D
    · intro n;exact div_nonneg (true_area_centering (P n) (d n)).1 (mul_pos (P n) (s0 n)).le
    · intro n
      apply (div_le_iff₀ (mul_pos (P n) (s0 n))).mpr
      exact (true_area_centering (P n) (d n)).2.trans_eq (by field_simp [(s0 n).ne'])
  have Z:=E0.sub (A.mul U)
  rw [zero_sub,←neg_mul] at Z
  apply Z.congr'
  filter_upwards with n
  change E n-areaSecant (x n)*v n=_
  have S:=secant_smear (x n)
  rw [X n] at S
  have Q:(s n)^2=M n:=Real.sq_sqrt (P n).le
  have W:(M n)^2*(continuumArea (x n)-continuumArea b)=
      (M n*s n)*(areaSecant (x n)*v n):=by
    rw [S,←Q];field_simp [(s0 n).ne']
  change ((M n)^2*continuumArea (x n)-targetArea (M n) (d n))/(M n*s n)-areaSecant (x n)*v n=
    ((M n)^2*continuumArea b-targetArea (M n) (d n))/(M n*s n)
  field_simp [(P n).ne',(s0 n).ne']
  linarith only [W]

def temperature (n:ℕ):ℝ:=sqrt ((max 1 n:ℕ)/continuumArea b)
theorem temperature_pos (n:ℕ):0<temperature n:=Real.sqrt_pos.mpr
  (div_pos (by exact_mod_cast (show 0<max 1 n from lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))) continuum_area_at_center_pos)
theorem temperature_size (n:ℕ)(h:0<n):temperature n^2*continuumArea b=(n:ℝ):=by
  unfold temperature;rw [max_eq_right h,Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) continuum_area_at_center_pos.le)]
  field_simp [continuum_area_at_center_pos.ne']
theorem temperature_large:Tendsto temperature atTop atTop:=by
  have A:Tendsto (fun n:ℕ=>(n:ℝ)/continuumArea b) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_div_const continuum_area_at_center_pos
  apply (Real.tendsto_sqrt_atTop.comp A).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change sqrt ((n:ℝ)/continuumArea b)=sqrt ((max 1 n:ℕ)/continuumArea b)
  rw [max_eq_right hn]

theorem actual_integer_saddle (d:ℕ→ℕ) {u:ℝ}
    (H:Tendsto (fun n=>loc (temperature n) (d n)) atTop (𝓝 u)):
    Tendsto (fun n:ℕ=>((n:ℝ)-targetArea (temperature n) (d n))/(temperature n*sqrt (temperature n)))
      atTop (𝓝 (-(4*b)*u)):=by
  apply (physical_saddle_shift temperature temperature_pos temperature_large d H).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn;rw [temperature_size n hn]
#print axioms actual_integer_saddle
end KiwiLean.R007.SideCLT
