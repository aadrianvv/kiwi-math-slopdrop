import KiwiLean.R033.EndpointStieltjes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! More than the positive logarithmic clock: all compact right endpoint
frequencies, in both true coefficient directions, including frequency zero
and an atom at the cutoff. The constant does not blow up at zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Finset MeasureTheory Real
def rightSlope (rev:Bool)(w R:ℝ):ℝ:=if rev then w/R else -(w/R)
def rightOffset (rev:Bool)(w R J:ℝ):ℝ:=if rev then -(w/R)*J else 0
def rightWeight (rev:Bool)(w R J y:ℝ):ℝ:=exp (rightOffset rev w R J + rightSlope rev w R*y)
theorem rightWeight_deriv (rev:Bool)(w R J y:ℝ):
    HasDerivAt (rightWeight rev w R J) (rightSlope rev w R*rightWeight rev w R J y) y:=by
  let c:=rightSlope rev w R
  let b:=rightOffset rev w R J
  have H:=((hasDerivAt_id y).const_mul c).const_add b
  change HasDerivAt (fun x:ℝ=>exp (b+c*x)) (c*exp (b+c*y)) y
  simpa only [id_eq,mul_one,mul_comm (exp _) _] using H.exp
theorem rightWeight_le_one {a b J w R:ℝ}(a0:0≤a)(rJ:b≤J)(w0:0≤w)(r0:0<R)
    (rev:Bool){y:ℝ}(hy:y∈Icc a b):rightWeight rev w R J y≤1:=by
  have l:=div_nonneg w0 r0.le
  unfold rightWeight
  apply exp_le_one_iff.mpr
  cases rev <;>simp only [rightOffset,rightSlope,Bool.false_eq_true,ite_false,ite_true,zero_add]
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr l) (a0.trans hy.1)
  · nlinarith only [mul_nonneg l (sub_nonneg.mpr (hy.2.trans rJ))]
theorem rightFrequency_block_gap {ι:Type*}[Fintype ι]{a b J w R M:ℝ}
    (a0:0≤a)(ab:a≤b)(bJ:b≤J)(r0:0<R)(width:b-a≤R)(w0:0≤w)
    (rev:Bool)(x u:ι→ℝ)(ax:∀i,a≤x i)(W:ℝ→ℝ)(cw:Continuous W)
    (bound:∀y∈Icc a b,|(∑i,epStep (x i) (u i) y)-W y|≤M):
    |(∑i,if x i<b then rightWeight rev w R J (x i)*u i else 0)-
       endpointIntegral a b (rightWeight rev w R J) (fun y=>rightSlope rev w R*rightWeight rev w R J y) W|≤(1+w)*M:=by
  have l:=div_nonneg w0 r0.le
  have absx(y):|rightWeight rev w R J y|=rightWeight rev w R J y:=abs_of_pos (exp_pos _)
  have gs:|rightSlope rev w R|=w/R:=by cases rev <;>simp [rightSlope,abs_of_nonneg l]
  have C:Continuous (fun y=>rightSlope rev w R*rightWeight rev w R J y):=by unfold rightWeight;fun_prop
  have T:=physical_endpoint_gap ab x u ax W cw C (rightWeight_deriv rev w R J) bound
      (show |rightWeight rev w R J b|≤1 by rw [absx];exact rightWeight_le_one a0 bJ w0 r0 rev ⟨ab,le_rfl⟩)
      (show ∀y∈Icc a b,|rightSlope rev w R*rightWeight rev w R J y|≤w/R by
        intro y hy;rw [abs_mul,gs,absx];exact mul_le_of_le_one_right l (rightWeight_le_one a0 bJ w0 r0 rev hy))
  have M0:0≤M:=(abs_nonneg _).trans (bound b ⟨ab,le_rfl⟩)
  apply T.trans
  apply mul_le_mul_of_nonneg_right _ M0
  have H:=mul_le_mul_of_nonneg_left width l
  have E:w/R*R=w:=by field_simp
  linarith only [H,E]
#print axioms rightFrequency_block_gap
end KiwiLean.R033
