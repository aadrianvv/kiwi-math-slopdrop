import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
/-! Exact ordinary finite-volume least-squares centering. This
converts the local segment pair estimate to a true spectral gap and
does not require a separate moment or martingale assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set
variable {X:Type*} [MeasurableSpace X]

theorem actual_deviation_read (ν:Measure X) [IsFiniteMeasure ν] (F:X→ℝ) (i:Integrable F ν)
    (i2:Integrable (fun x=>(F x)^2) ν) (a:ℝ):
    (∫x,(F x-a)^2 ∂ν)=(∫x,(F x)^2 ∂ν)-2*a*(∫x,F x ∂ν)+ν.real univ*a^2 := by
  have eq:(fun x=>(F x-a)^2)=fun x=>(F x)^2+(-2*a)*F x+a^2:=by funext x;ring
  have hi:Integrable (fun x=>(F x)^2+(-2*a)*F x) ν:=i2.add (i.const_mul (-2*a))
  rw [eq,integral_add (f:=fun x=>(F x)^2+(-2*a)*F x) (g:=fun _ :X=>a^2) hi (integrable_const (a^2)),
    integral_add (f:=fun x=>(F x)^2) (g:=fun x=>(-2*a)*F x) i2 (i.const_mul (-2*a)),
    integral_const_mul,integral_const,smul_eq_mul]
  ring

theorem actual_mean_minimizes (ν:Measure X) [IsFiniteMeasure ν] (F:X→ℝ) (i:Integrable F ν)
    (i2:Integrable (fun x=>(F x)^2) ν) (p:0<ν.real univ) (a:ℝ) :
    (∫x,(F x-(∫z,F z ∂ν)/ν.real univ)^2 ∂ν)≤(∫x,(F x-a)^2 ∂ν) :=by
  let m:=(∫z,F z ∂ν)/ν.real univ
  have e:(∫z,F z ∂ν)=m*ν.real univ:=by unfold m;field_simp
  rw [actual_deviation_read ν F i i2,actual_deviation_read ν F i i2]
  change _-2*m*(∫x,F x ∂ν)+ν.real univ*m^2 ≤ _
  rw [e]
  nlinarith only [mul_nonneg p.le (sq_nonneg (m-a))]

#print axioms actual_mean_minimizes
end KiwiLean.S0003
