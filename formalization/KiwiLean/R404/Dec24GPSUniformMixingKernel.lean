import KiwiLean.R404.Dec24GPSGlobalCoarseKernel
import KiwiLean.R404.Dec24GPSWiredSecondMoment
import KiwiLean.R404.Dec24GPSRank16RSWInputs
/-! Native small centered correlation with the same integrable kernel
that controls overlapping blocks. The required buffer multiplier is
fixed before the mesh, by two ordinary RSW exponents; no area law or
covariance input is used. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Filter Real Metric MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross
open scoped ENNReal Topology

theorem uniform_centered_pair_small {d0 : ℝ} (pos : 0<d0)
    (sharp : Tendsto (fun r : ℝ=>r^armExponent*diskProb r) atTop (𝓝 d0)) :
    ∃ c C : ℝ, 0<c ∧ c≤1 ∧ 0<C ∧ ∀ ε : ℝ, 0<ε → ∃ k : ℕ, (1-c)^k≤1/2 ∧
      ∀ {o : ℂ} {B : ℝ} (x y : AreaProbe c (gpsCenterDisk o B)),
      dist (center x.site) o≤B/4 → dist (center y.site) o≤B/4 → y.scale=x.scale →
      x.m=k → x.j=k → y.m=k → y.j=k → x.Away y.block → y.Away x.block →
      |∫w,x.resid w*y.resid w ∂(siteLaw critical)|≤
        ε*C*(1+(latticeDist x.site y.site:ℝ))^(-(2*armExponent)) := by
  obtain ⟨p,hp⟩:=actual_area_rsw
  obtain ⟨c,hc⟩:=hp.annularSearch
  have rs:=hp.attachment
  obtain ⟨C,cp,env⟩:=global_coarse_pair_kernel (c:=c) rs pos sharp
  have F:=circuitFailureFactor_bounds rs hc
  have lq:=tendsto_pow_atTop_nhds_zero_of_lt_one F.1.le F.2
  have ls:=tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hc.le_one) (by linarith only [hc.pos]:1-c<1)
  have both : Tendsto (fun j : ℕ=>2*((circuitFailureFactor (p^4) c)^j+(1-c)^j)) atTop (𝓝 0):=by
    simpa only [add_zero,mul_zero] using (lq.add ls).const_mul (2:ℝ)
  refine ⟨c,C,hc.pos,hc.le_one,cp,?_⟩
  intro ε ep
  have th := (both.eventually_lt_const (show 0<min 1 (ε/3) from lt_min zero_lt_one (by linarith))).and
             (ls.eventually_lt_const (by norm_num: (0:ℝ)<1/2))
  obtain ⟨k,small,cheap⟩:=th.exists
  refine ⟨k,cheap.le,?_⟩
  intro o B x y sx sy same xm xj ym yj far back
  have EX : x.error (p^4)<min 1 (ε/3) := by simpa only [AreaProbe.error,xm,xj] using small
  have EY : y.error (p^4)<min 1 (ε/3) := by simpa only [AreaProbe.error,ym,yj] using small
  have coef : x.error (p^4)*(2+y.error (p^4))≤ε := by
    have X:=EX.trans_le (min_le_right _ _)
    have Y:=EY.trans_le (min_le_left _ _)
    have nonneg:=x.error_nonneg rs hc
    nlinarith only [X,mul_le_mul_of_nonneg_left Y.le nonneg]
  have raw:=actual_centered_pair rs hc actual_area_exterior x y far back
  have kin:=env x y sx sy same
  have factor : 0≤x.arm*y.arm*(siteLaw critical).real (x.boxHit∩y.boxHit):=
    mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg
  rw [AreaProbe.residual_product_mean]
  calc |x.kernel y| ≤ (x.error (p^4)*(2+y.error (p^4)))*(x.arm*y.arm*(siteLaw critical).real (x.boxHit∩y.boxHit)) := by
         apply raw.trans_eq;ring
       _ ≤ ε*(x.arm*y.arm*(siteLaw critical).real (x.boxHit∩y.boxHit)) := mul_le_mul_of_nonneg_right coef factor
       _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left kin ep.le

#print axioms uniform_centered_pair_small
end KiwiLean.R404.GPSOccupation
end
