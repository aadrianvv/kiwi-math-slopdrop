import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! Transfer from bounded continuous finite-read observables. The error
price needs only the physical L¹ of the signed three-event discrepancy
and the ordinary L² arm count. No moment bound on a possibly overcounting
proxy is needed, and no independence of either error from the cluster is
used. -/
noncomputable section
namespace KiwiLean.R404.TerminalArea
open MeasureTheory Set Real
open scoped ENNReal
variable {Ω:Type*} [MeasurableSpace Ω]

private theorem clip_diff (x y M:ℝ):|min x M-min y M|≤|x-y|:=by
  rcases le_total x M with xm|mx <;> rcases le_total y M with ym|my
  · rw [min_eq_left xm,min_eq_left ym]
  · rw [min_eq_left xm,min_eq_right my,abs_of_nonpos (sub_nonpos.mpr xm),abs_of_nonpos (sub_nonpos.mpr (xm.trans my))]
    linarith
  · rw [min_eq_right mx,min_eq_left ym,abs_of_nonneg (sub_nonneg.mpr ym),abs_of_nonneg (sub_nonneg.mpr (ym.trans mx))]
    linarith
  · rw [min_eq_right mx,min_eq_right my,sub_self,abs_zero];exact abs_nonneg _

theorem finite_read_cutoff_bound {x y T e ε M C:ℝ}(x0:0≤x)(y0:0≤y)(tp:0≤T)(ep:0≤e)
    (εp:0<ε)(mp:0<M)(cp:0≤C)(close:e≤ε→|x-y|≤C*ε*T):
    |x-min y M|≤x^2/M+C*ε*T+(M/ε)*e:=by
  have loss:|x-min x M|≤x^2/M:=by
    rcases le_total x M with xm|mx
    · rw [min_eq_left xm,sub_self,abs_zero];exact div_nonneg (sq_nonneg _) mp.le
    · rw [min_eq_right mx,abs_of_nonneg (sub_nonneg.mpr mx),le_div_iff₀ mp]
      nlinarith only [sq_nonneg M,mul_nonneg x0 (sub_nonneg.mpr mx)]
  have right:|min x M-min y M|≤C*ε*T+(M/ε)*e:=by
    by_cases good:e≤ε
    · exact (clip_diff _ _ _).trans ((close good).trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg mp.le εp.le) ep)))
    · have bounded:|min x M-min y M|≤M:=abs_le.mpr ⟨by linarith only [le_min x0 mp.le,min_le_right y M],by linarith only [min_le_right x M,le_min y0 mp.le]⟩
      have pay:M≤(M/ε)*e:=by
        calc M=(M/ε)*ε:=by field_simp [εp.ne']
             _≤_:=mul_le_mul_of_nonneg_left (le_of_not_ge good) (div_nonneg mp.le εp.le)
      exact bounded.trans (pay.trans (le_add_of_nonneg_left (mul_nonneg (mul_nonneg cp εp.le) tp)))
  calc _≤|x-min x M|+|min x M-min y M|:=abs_sub_le _ _ _
       _≤_:=by linarith only [loss,right]

theorem finite_read_expectation_bound (μ:Measure Ω)(X Y T E:Ω→ℝ){ε M C:ℝ}
    (x0:∀v,0≤X v)(y0:∀v,0≤Y v)(t0:∀v,0≤T v)(e0:∀v,0≤E v)
    (εp:0<ε)(mp:0<M)(cp:0≤C)(localClose:∀v,E v≤ε→|X v-Y v|≤C*ε*T v)
    (xI:Integrable X μ)(clipI:Integrable (fun v=>min (Y v) M) μ)(sqI:Integrable (fun v=>X v^2) μ)
    (tI:Integrable T μ)(eI:Integrable E μ):
    |(∫v,X v ∂μ)-(∫v,min (Y v) M ∂μ)|≤(∫v,X v^2 ∂μ)/M+C*ε*(∫v,T v ∂μ)+(M/ε)*(∫v,E v ∂μ):=by
  rw [←integral_sub xI clipI]
  have J1:=sqI.div_const M
  have J2:=tI.const_mul (C*ε)
  have J3:=eI.const_mul (M/ε)
  have both:Integrable (fun v=>X v^2/M+C*ε*T v) μ:=J1.add J2
  calc _≤∫v,|X v-min (Y v) M| ∂μ:=abs_integral_le_integral_abs
       _≤∫v,(X v^2/M+C*ε*T v+(M/ε)*E v) ∂μ:=integral_mono (xI.sub clipI).abs ((J1.add J2).add J3)
            (fun v=>finite_read_cutoff_bound (x0 v) (y0 v) (t0 v) (e0 v) εp mp cp (localClose v))
       _= _:=by rw [integral_add both J3,integral_add J1 J2,integral_div,integral_const_mul,integral_const_mul]

#print axioms finite_read_cutoff_bound
#print axioms finite_read_expectation_bound
end KiwiLean.R404.TerminalArea
end
