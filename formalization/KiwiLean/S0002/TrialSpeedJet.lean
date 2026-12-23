import KiwiLean.S0002.TrialGeometry
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace KiwiLean.S0002.PhysicalFourier
open Real
open scoped InnerProductSpace
noncomputable section

/-! True round speed of the graph is a positive scalar, whose derivative
and curvature at zero are exact. -/
def trialSpeed (h k ε : ℝ) := Real.sqrt (1+(ε*h)^2+(ε*k)^2)/(1+(ε*h)^2)

theorem trialSpeed_pos (h k ε : ℝ) : 0 < trialSpeed h k ε := by unfold trialSpeed; positivity

theorem trialSpeed_actual (b v n : E) (hb : ‖b‖=1) (hv : ‖v‖=1) (hn : ‖n‖=1)
    (hbv : ⟪b,v⟫_ℝ=0) (hbn : ⟪b,n⟫_ℝ=0) (hvn : ⟪v,n⟫_ℝ=0) (h k ε : ℝ) :
    ‖trialVel b v n h k ε‖=trialSpeed h k ε := by
  have T := trial_speed_sq b v n hb hv hn hbv hbn hvn h k ε
  have S : trialSpeed h k ε ^ 2 = (1+(ε*h)^2+(ε*k)^2)/(1+(ε*h)^2)^2 := by
    unfold trialSpeed; rw [div_pow,Real.sq_sqrt (by positivity)]
  nlinarith only [T,S,norm_nonneg (trialVel b v n h k ε),(trialSpeed_pos h k ε).le]

theorem trialSpeed_zero (h k : ℝ) : trialSpeed h k 0=1 := by simp [trialSpeed]

theorem trialSpeed_jet (h k : ℝ) : deriv (trialSpeed h k) 0=0 ∧
    deriv (deriv (trialSpeed h k)) 0=k^2-h^2 := by
  let a (ε : ℝ) := Real.sqrt (1+(ε*h)^2+(ε*k)^2)
  let b (ε : ℝ) := 1+(ε*h)^2
  have al (ε : ℝ) : 0<a ε := by dsimp [a]; positivity
  have bl (ε : ℝ) : 0<b ε := by dsimp [b]; positivity
  have ad (ε : ℝ) : HasDerivAt a (ε*(h^2+k^2)/a ε) ε := by
    have H := ((((hasDerivAt_id ε).mul_const h).pow 2).const_add 1).add (((hasDerivAt_id ε).mul_const k).pow 2)
    convert H.sqrt (by positivity : 1+(ε*h)^2+(ε*k)^2≠0) using 1
    · rfl
    · dsimp [a]; field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0<1+(ε*h)^2+(ε*k)^2)]
  have bd (ε : ℝ) : HasDerivAt b (2*ε*h^2) ε := by
    convert (((hasDerivAt_id ε).mul_const h).pow 2).const_add 1 using 1
    · rfl
    · simp [id]; ring
  have d2 (ε : ℝ) : deriv (trialSpeed h k) ε =
      (ε*(h^2+k^2)/a ε*b ε-a ε*(2*ε*h^2))/(b ε)^2 := ((ad ε).div (bd ε) (bl ε).ne').deriv
  have a0 : a 0=1 := by simp [a]
  have b0 : b 0=1 := by simp [b]
  constructor
  · rw [d2,a0,b0];ring
  · rw [funext d2]
    let x := (((hasDerivAt_id (0:ℝ)).mul_const (h^2+k^2)).div (ad 0) (al 0).ne').mul (bd 0)
    let y := (ad 0).mul (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (h^2))
    have d := ((x.sub y).div ((bd 0).pow 2) (pow_ne_zero _ (bl 0).ne')).deriv
    change deriv (fun x => (x * (h^2+k^2) / a x * b x - a x * (2*x*h^2)) / b x^2) 0 = k^2-h^2
    convert d using 1
    · rfl
    · simp only [Pi.mul_apply,Pi.div_apply,Pi.sub_apply,Pi.pow_apply,id_eq,a0,b0]; ring

end
end KiwiLean.S0002.PhysicalFourier
