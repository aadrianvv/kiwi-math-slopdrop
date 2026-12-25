import KiwiLean.R007.CapRamp
import KiwiLean.R007.CompactNodalDensity
/-! Genuine physical Brownian increments on strict subintervals of an
observed cap lie in the closed span of the finite three-position loads.
This is the case needed for all rational raw noise cylinders. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology

def capIndicator (l r:ℝ):Driving:=
  indicatorConstLp (μ:=volume) 2 (measurableSet_Icc (a:=l) (b:=r)) isCompact_Icc.measure_lt_top.ne (1:ℝ)

theorem cap_ramp_memLp (l r:ℝ) {h:ℝ} (hh:0<h):MemLp (capRamp l r h) 2 volume:=by
  have cm:Continuous (capRamp l r h):=by unfold capRamp;fun_prop
  have gi:=memLp_indicator_const (μ:=volume) 2 (measurableSet_Icc (a:=l) (b:=r)).nullMeasurableSet (1:ℝ)
    (Or.inr isCompact_Icc.measure_lt_top.ne)
  apply gi.of_le cm.aestronglyMeasurable
  apply Eventually.of_forall;intro x
  by_cases b:x∈Icc l r
  · rw [indicator_of_mem b,Real.norm_eq_abs,abs_of_nonneg (cap_ramp_bounds ..).1,norm_one]
    exact (cap_ramp_bounds ..).2
  · rw [indicator_of_notMem b,cap_ramp_off l r hh b,norm_zero]

theorem cap_ramp_L2_price (l r:ℝ) {h:ℝ} (hh:0<h):
    ‖(cap_ramp_memLp l r hh).toLp _-capIndicator l r‖≤sqrt (2*h):=by
  let S:=Icc l (l+h)∪Icc (r-h) r
  have mS:MeasurableSet S:=measurableSet_Icc.union measurableSet_Icc
  have fS:volume S≠⊤:=(isCompact_Icc.union isCompact_Icc).measure_lt_top.ne
  let U:=indicatorConstLp (μ:=volume) 2 mS fS (1:ℝ)
  let A:=(cap_ramp_memLp l r hh).toLp (capRamp l r h)
  let B:=capIndicator l r
  have g:‖A-B‖≤‖U‖:=by
    apply Lp.norm_le_norm_of_ae_le
    have hu:⇑U=ᵐ[volume]S.indicator (fun _=>1):=indicatorConstLp_coeFn
    have hb:⇑B=ᵐ[volume](Icc l r).indicator (fun _=>1):=indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_sub A B,MemLp.coeFn_toLp (cap_ramp_memLp l r hh),hb,hu] with x e a b u
    change ‖(A-B) x‖≤‖U x‖;rw [e];change ‖A x-B x‖≤‖U x‖
    rw [a,b,u,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (indicator_nonneg (fun _ _=>zero_le_one) x)]
    exact cap_ramp_point_error l r hh x
  have sz:volume.real S≤2*h:=by
    apply (measureReal_union_le (μ:=volume) (Icc l (l+h)) (Icc (r-h) r)).trans
    rw [volume_real_Icc_of_le (by linarith : l≤l+h),volume_real_Icc_of_le (by linarith : r-h≤r)]
    linarith
  have normU:‖U‖=sqrt (volume.real S):=by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul,sqrt_eq_rpow]
    norm_num
  exact g.trans (normU.trans_le (Real.sqrt_le_sqrt sz))

theorem actual_interval_in_position_span {a b l r:ℝ} (al:a<l) (rb:r<b):
    capIndicator l r∈(Submodule.span ℝ (compactCells a b)).topologicalClosure:=by
  let h:=fun n:ℕ=>1/((n:ℝ)+1)
  have hp(n):0<h n:=by change 0<1/((n:ℝ)+1);positivity
  let v:=fun n=>(cap_ramp_memLp l r (hp n)).toLp (capRamp l r (h n))
  have vm(n):v n∈(Submodule.span ℝ (compactCells a b)).topologicalClosure:=
    compact_lipschitz_in_position_span al rb (v n) _ (MemLp.coeFn_toLp _)
      (fun x hx=>cap_ramp_off l r (hp n) hx) (one_div_nonneg.mpr (hp n).le)
      (cap_ramp_lipschitz l r (hp n)) (fun x=>by rw [abs_of_nonneg (cap_ramp_bounds ..).1];exact (cap_ramp_bounds ..).2)
  have zero:Tendsto h atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have er:Tendsto (fun n=>sqrt (2*h n)) atTop (𝓝 0):=by simpa only [mul_zero,sqrt_zero] using (zero.const_mul 2).sqrt
  have yes:Tendsto v atTop (𝓝 (capIndicator l r)):=tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _=>norm_nonneg _) (fun n=>cap_ramp_L2_price l r (hp n)) er)
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto yes (Eventually.of_forall vm)
#print axioms cap_ramp_L2_price
#print axioms actual_interval_in_position_span
end KiwiLean.R007.Gaussian
