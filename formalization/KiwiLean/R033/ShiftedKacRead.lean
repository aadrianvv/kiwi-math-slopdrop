import KiwiLean.R033.PrimitiveProfile
import KiwiLean.R033.IIDCovariance
/-! Remove the frequency shift exactly rather than introduce a
time-varying error. The whole target test, not individual coefficients
or reference marks, is multiplied by one strictly positive number. Thus
the true polynomial sign agrees with the atoms placed at j+2 for
every time and coefficient vector, with arbitrary zero atoms allowed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def shiftedKacRead (d:ℕ)(v:ℕ→ℝ)(ε t:ℝ):ℝ:=
  ∑j∈range d,pulse t ((j:ℝ)+2)*(v j*ε^j)
theorem two_offset_pulse (j:ℕ)(t:ℝ):
    pulse t ((j:ℝ)+2)=pulse t 2*exp (-exp (-t))^j:=by
  unfold pulse
  rw [←Real.exp_nat_mul]
  rw [show -exp (-t)*((j:ℝ)+2)= -exp (-t)*2+(j:ℝ)*(-exp (-t)) by ring,Real.exp_add]
  ring

theorem shiftedKacRead_actual (d:ℕ)(v:ℕ→ℝ)(ε t:ℝ):
   shiftedKacRead d v ε t=pulse t 2*(kac d v).eval (ε*exp (-exp (-t))):=by
  rw [shiftedKacRead,kac_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [two_offset_pulse,mul_pow]
  ring
theorem shiftedKacRead_sign (d:ℕ)(v:ℕ→ℝ)(ε t:ℝ):
    (0<shiftedKacRead d v ε t ↔ 0<(kac d v).eval (ε*exp (-exp (-t)))) ∧
    (shiftedKacRead d v ε t=0 ↔ (kac d v).eval (ε*exp (-exp (-t)))=0):=by
  have P:0<pulse t 2:=by unfold pulse;positivity
  rw [shiftedKacRead_actual]
  simp [P,P.ne']
theorem pulse_shifted_reversal {n j:ℕ}(hj:j≤n):
    ((n-j:ℕ):ℝ)+2=(n:ℝ)+4-((j:ℝ)+2):=by rw [Nat.cast_sub hj];ring
theorem oppositeStartsAfter {m n j:ℕ}(mn:4*m≤n)(low:j<2*m):
    (2*m+2:ℕ)≤n-j+2:=by omega
#print axioms shiftedKacRead_sign
#print axioms pulse_shifted_reversal
end KiwiLean.R033
