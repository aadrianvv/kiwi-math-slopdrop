import KiwiLean.R033.MaximalL2
import KiwiLean.R033.DyadSequenceLaw
/-! Genuine ordinary second moment of the maximum of all signed
partial sums in an original iid coefficient block; even the negative
argument is treated for asymmetric laws, not by symmetry. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal ProbabilityTheory
def signedRowRun (s:ℝ)(a n:ℕ)(v:ℕ→ℝ):ℝ:=runAbs (fun j=>s^j*v (a+j)) n
theorem signedRowRun_meas (s:ℝ)(a n:ℕ):Measurable (signedRowRun s a n):=
  (runAbs_meas n).comp (Measurable.of_eval (fun j=>measurable_const.mul (measurable_pi_apply (a+j))))
theorem iid_signed_row_L2 (ν:Measure ℝ)[IsProbabilityMeasure ν](H:MemLp (fun x:ℝ=>x) 2 ν)
    (H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1){s:ℝ}(sg:s^2=1)(a n:ℕ):
    let V:=Measure.infinitePi (fun _:ℕ=>ν)
    MemLp (signedRowRun s a n) 2 V ∧ (∫v,signedRowRun s a n v^2 ∂V)≤4*(n:ℝ):=by
  let V:=Measure.infinitePi (fun _:ℕ=>ν)
  let X:=fun (j:ℕ)(v:ℕ→ℝ)=>s^j*v (a+j)
  let Y:=fun (j:ℕ)(v:ℕ→ℝ)=>v j
  have P(j:ℕ):MeasurePreserving (Y j) V ν:=measurePreserving_eval_infinitePi (fun _:ℕ=>ν) j
  have indep:iIndepFun Y V:=iIndepFun_infinitePi (X:=fun _ x=>x) (fun _=>measurable_id)
  have ix:iIndepFun X V:=(indep.precomp (g:=fun j=>a+j) (fun _ _ h=>Nat.add_left_cancel h)).comp
      (fun j x=>s^j*x) (fun _=>measurable_const.mul measurable_id)
  have meas(j:ℕ):Measurable (X j):=measurable_const.mul (P (a+j)).measurable
  have l(j:ℕ):MemLp (X j) 2 V:=((P (a+j)).hasLaw.memLp_comp H).const_mul _
  have ea(j:ℕ):(∫v,Y (a+j) v ∂V)=0:=
    ((P (a+j)).hasLaw.integral_comp (f:=fun x:ℝ=>x) aestronglyMeasurable_id).trans H0
  have ex(j:ℕ):(∫v,X j v ∂V)=0:=by change (∫v,s^j*Y (a+j) v ∂V)=_;rw [integral_const_mul,ea,mul_zero]
  have V0:Var[fun x:ℝ=>x;ν]=1:=by rw [variance_of_integral_eq_zero H.aemeasurable H0,H2]
  have va(j:ℕ):Var[Y (a+j);V]=1:=((P (a+j)).variance_fun_comp (f:=fun x:ℝ=>x) measurable_id.aemeasurable).trans V0
  have vx(j:ℕ):Var[X j;V]=1:=by
    change Var[fun v=>s^j*Y (a+j) v;V]=_
    rw [variance_const_mul,va,mul_one,←pow_mul,Nat.mul_comm, pow_mul,sg,one_pow]
  change MemLp (fun v=>runAbs (fun j=>X j v) n) 2 V ∧ (∫v,runAbs (fun j=>X j v) n^2 ∂V)≤4*(n:ℝ)
  exact ⟨runAbs_memLp meas l n,by
    simpa only [vx,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      using independent_maximal_L2 ix meas l ex n⟩
#print axioms iid_signed_row_L2
end KiwiLean.R033
