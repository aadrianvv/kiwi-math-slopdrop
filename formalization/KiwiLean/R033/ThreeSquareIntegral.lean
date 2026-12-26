import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
/-! An integral quadratic-envelope estimate with no independence hypotheses
on the three errors. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Filter Real
theorem three_square_integral {Y:Type*}[MeasurableSpace Y](Q:Measure Y)
    (d a b:Y→ℝ)(md:Measurable d)(ma:Measurable a)(mb:Measurable b)
    (I:Integrable (fun z=>d z^2) Q)(Ia:Integrable (fun z=>a z^2) Q)(Ib:Integrable (fun z=>b z^2) Q)(k:ℝ):
    Integrable (fun z=>(d z+k*(a z+b z))^2) Q ∧
    (∫z,(d z+k*(a z+b z))^2 ∂Q)≤3*(∫z,d z^2 ∂Q)+3*k^2*((∫z,a z^2 ∂Q)+(∫z,b z^2 ∂Q)):=by
  let M:=fun z:Y=>3*d z^2+(3*k^2)*(a z^2+b z^2)
  have im:Integrable M Q:=(I.const_mul 3).add ((Ia.add Ib).const_mul _)
  have me:Measurable (fun z=>(d z+k*(a z+b z))^2):=(md.add (measurable_const.mul (ma.add mb))).pow_const _
  have cap(z): (d z+k*(a z+b z))^2≤M z:=by
    dsimp only [M];nlinarith only [sq_nonneg (d z-k*a z),sq_nonneg (d z-k*b z),sq_nonneg (k*a z-k*b z)]
  have ie:Integrable (fun z=>(d z+k*(a z+b z))^2) Q:=im.mono' me.aestronglyMeasurable
    (ae_of_all _ (fun z=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (d z+k*(a z+b z)))] using cap z))
  refine ⟨ie,(integral_mono ie im cap).trans_eq ?_⟩
  have split:(∫z,M z ∂Q)=(∫z,3*d z^2 ∂Q)+(∫z,(3*k^2)*(a z^2+b z^2) ∂Q):=
    integral_add (f:=fun z=>3*d z^2) (g:=fun z=>(3*k^2)*(a z^2+b z^2))
       (I.const_mul 3) ((Ia.add Ib).const_mul _)
  have ab:(∫z,a z^2+b z^2 ∂Q)=(∫z,a z^2 ∂Q)+(∫z,b z^2 ∂Q):=integral_add Ia Ib
  rw [split,integral_const_mul,integral_const_mul,ab]
#print axioms three_square_integral
end KiwiLean.R033
