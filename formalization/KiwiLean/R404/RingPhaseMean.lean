import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic
/-! # Mean-square rigidity of a nearly extremal, normalized moving chart
An annulus sandwich does NOT force pointwise boundary angles to converge.
It does, however, give a quantitative mean-square estimate on the actual
boundary. This is the estimate needed for selecting four *good* boundary
marks without assuming regularity of all boundary points. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Real Complex Metric
open scoped Topology
theorem near_extremal_boundary_energy {f:ℂ→ℂ} (reg:DiffContOnCl ℂ f (ball 0 1)) (zero:f 0=0)
    {t u:ℝ} (up:0≤u) (bound:∀ z:ℂ,‖z‖=1 → ‖f z‖≤u) (speed:t≤(deriv f 0).re):
    circleAverage (fun z:ℂ=>‖f z-(u:ℂ)*z‖^2) 0 1≤2*u*(u-t) := by
  let h:=dslope f 0
  have inside:ball (0:ℂ) 1∈𝓝 (0:ℂ):=ball_mem_nhds _ zero_lt_one
  have disk:=reg.2
  rw [closure_ball (0:ℂ) one_ne_zero] at disk
  have con:ContinuousOn h (closedBall 0 1):=(continuousOn_dslope (closedBall_mem_nhds _ zero_lt_one)).mpr
    ⟨disk,reg.1.differentiableAt inside⟩
  have hr:DiffContOnCl ℂ h (ball 0 1):=⟨(Complex.differentiableOn_dslope inside).mpr reg.1,by
    rwa [closure_ball (0:ℂ) one_ne_zero]⟩
  have avg:circleAverage h 0 1=deriv f 0:=by
    have m:=DiffContOnCl.circleAverage (c:=(0:ℂ)) (R:=(1:ℝ)) (by simpa only [abs_one] using hr)
    simpa only [h,dslope_same] using m
  have hc:=con.mono (sphere_subset_closedBall)
  have hc':CircleIntegrable h 0 1:=hc.circleIntegrable zero_le_one
  have reav:circleAverage (fun z=>(h z).re) 0 1=(deriv f 0).re:=by
    simpa only [Function.comp_def,Complex.reCLM_apply,avg] using Complex.reCLM.circleAverage_comp_comm hc'
  have rc:ContinuousOn (fun z=>(h z).re) (sphere 0 1):=Complex.continuous_re.comp_continuousOn hc
  have rc':=rc.circleIntegrable zero_le_one
  have sc:ContinuousOn (fun z:ℂ=>2*u*(u-(h z).re)) (sphere 0 1):=continuousOn_const.mul (continuousOn_const.sub rc)
  have fc:ContinuousOn (fun z:ℂ=>‖f z-(u:ℂ)*z‖^2) (sphere 0 1):=
    ((disk.mono sphere_subset_closedBall).sub (continuous_const.mul continuous_id).continuousOn).norm.pow _
  have compare:=Real.circleAverage_mono (fc.circleIntegrable zero_le_one) (sc.circleIntegrable zero_le_one) (fun z hz=>by
    have nz:‖z‖=1:=by simpa only [abs_one,mem_sphere,dist_zero_right] using hz
    have zne:z≠0:=by intro bad;rw [bad,norm_zero] at nz;norm_num at nz
    have prod:z*h z=f z:=by
      simp only [h,dslope_of_ne _ zne,slope,sub_zero,zero,vsub_eq_sub,smul_eq_mul,mul_inv_cancel_left₀ zne]
    have wbound:‖h z‖≤u:=by simpa only [←prod,norm_mul,nz,one_mul] using bound z nz
    have normeq:‖f z-(u:ℂ)*z‖=‖h z-u‖:=by calc
      _=‖z*(h z-u)‖:=by rw [mul_sub,prod,mul_comm z (u:ℂ)]
      _=_:=by rw [norm_mul,nz,one_mul]
    rw [normeq]
    have n2:=pow_le_pow_left₀ (norm_nonneg _) wbound 2
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,sub_zero] at n2 ⊢
    nlinarith only [n2])
  have calcavg:circleAverage (fun z:ℂ=>2*u*(u-(h z).re)) 0 1=2*u*(u-(deriv f 0).re):=by
    change circleAverage (fun z:ℂ=>(2*u) • (u-(h z).re)) 0 1=_
    rw [circleAverage_fun_smul,circleAverage_fun_sub (circleIntegrable_const ..) rc',circleAverage_const,reav]
    rfl
  rw [calcavg] at compare
  exact compare.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left speed u) (by positivity))
#print axioms near_extremal_boundary_energy
end KiwiLean.R404.RingTransfer
