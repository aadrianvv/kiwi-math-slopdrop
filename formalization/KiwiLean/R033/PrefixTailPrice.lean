import KiwiLean.R033.PrefixTempered
import KiwiLean.R033.ConditionalStreamLaw
/-! An arbitrary weak endpoint law with polynomial prefix cost is
automatically tame enough for uniform convergence of the Kac power
series on every smaller real disk. There is no assumption of independence
or even a first moment for that limiting law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology

theorem unit_square_tail {ν:Measure ℝ}[IsProbabilityMeasure ν](I:Integrable (fun x:ℝ=>x^2) ν)
    (J:(∫x,x^2 ∂ν)=1){t:ℝ}(t0:0<t):
    ν.real {x:ℝ|1/t≤|x|}≤t^2:=by
  let A:= {x:ℝ|1/t≤|x|}
  let B:= {x:ℝ|(1/t)^2≤x^2}
  have sub:A⊆B:=by
    intro x h
    change 1/t≤|x| at h
    change (1/t)^2≤x^2
    simpa only [sq_abs] using pow_le_pow_left₀ (one_div_nonneg.mpr t0.le) h 2
  have P:=mul_meas_ge_le_integral_of_nonneg (μ:=ν) (f:=fun x:ℝ=>x^2)
      (ae_of_all _ (fun x=>sq_nonneg x)) I ((1/t)^2)
  change (1/t)^2*ν.real B≤_ at P
  rw [J] at P
  have cost:=mul_le_mul_of_nonneg_left P (sq_nonneg t)
  have f:t^2*(1/t)^2=1:=by rw [←mul_pow,mul_one_div_cancel t0.ne',one_pow]
  rw [←mul_assoc,f,one_mul,mul_one] at cost
  exact (measureReal_mono sub).trans cost

theorem weak_priced_kac_tail {ν:Measure ℝ}[IsProbabilityMeasure ν]
    (I:Integrable (fun x:ℝ=>x^2) ν)(J:(∫x,x^2 ∂ν)=1)
    (μ:ProbabilityMeasure (ℕ→ℝ)){D:ℝ}(dp:0<D)(k:ℕ)
    (price:∀m:ℕ,0<m→∀E:Set (Fin m→ℝ),MeasurableSet E→
       ((μ:Measure (ℕ→ℝ)).real (seqPrefix m ⁻¹' E))^2≤D*(m:ℝ)^k*(Measure.pi (fun _:Fin m=>ν)).real E)
    {r s:ℝ}(r0:0≤r)(rs:r<s)(s1:s<1):
    ∀ᵐ v ∂(μ:Measure (ℕ→ℝ)),∀ᶠ n:ℕ in atTop,∀x:ℝ,|x|≤r→|kacSeries v x-(kac n v).eval x|≤s^n:=by
  have s0:=r0.trans_lt rs
  obtain ⟨t,rt,t1⟩:=exists_between ((div_lt_one s0).mpr rs)
  have t0:0<t:=(div_nonneg r0 s0.le).trans_lt rt
  have ratio:r/t<s:=by apply (div_lt_iff₀ t0).mpr;have Z:=(div_lt_iff₀ s0).mp rt;linarith
  have env:∀ᵐ v ∂(μ:Measure (ℕ→ℝ)),∀ᶠ i:ℕ in atTop,|v i|≤1/t^i:=by
    apply ae_tempered_of_square_price (D:=D) (fun (i:ℕ)(v:ℕ→ℝ)=>v i) k t0 t1
    intro i
    let B: Set ℝ:={x|1/t^i≤|x|}
    have mB:MeasurableSet B:=measurableSet_le measurable_const continuous_abs.measurable
    let e:=fun v:Fin (i+1)→ℝ=>v (Fin.last i)
    have E:=price (i+1) (by omega) (e ⁻¹' B) ((measurable_pi_apply _) mB)
    have P:MeasurePreserving e (Measure.pi (fun _:Fin (i+1)=>ν)) ν:=measurePreserving_eval _ _
    have M:(Measure.pi (fun _:Fin (i+1)=>ν)).real (e ⁻¹' B)=ν.real B:=congrArg ENNReal.toReal (P.measure_preimage mB.nullMeasurableSet)
    rw [M,Nat.cast_succ] at E
    exact E.trans (mul_le_mul_of_nonneg_left (unit_square_tail I J (pow_pos t0 i)) (mul_nonneg dp.le (by positivity)))
  filter_upwards [env] with v h
  exact compact_power_series_tail v r0 t0 s0 s1 ratio h
#print axioms weak_priced_kac_tail
end KiwiLean.R033
