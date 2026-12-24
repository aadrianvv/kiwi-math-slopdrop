import KiwiLean.S0002.TrialSpeedJet
import KiwiLean.S0002.RadialJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! A variable curve normal graph needs the mixed ε/profile derivative,
not the fixed-frame scalar jet alone. In the quartic equator case both
first variation and tangential derivative vanish at zero. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real
open _root_.KiwiLean.S0002.Pullback

def shiftedDen (d : ℝ→ℝ) (ε : ℝ) := denominator (d ε) ε

theorem shiftedDen_jet (d : ℝ→ℝ) (hd : ContDiff ℝ 2 d) (d0 : d 0=0) :
    shiftedDen d 0=1 ∧ deriv (shiftedDen d) 0=0 ∧ deriv (deriv (shiftedDen d)) 0=0 := by
  let j (t : ℝ) := t*d t
  have jD : ∀ t,HasDerivAt j (d t+t*deriv d t) t := fun t ↦ by
    convert (hasDerivAt_id t).mul ((hd.differentiable (by decide) t).hasDerivAt) using 1
    · rfl
    · simp [id]
  have DP : ∀ t,0<shiftedDen d t := by intro t; unfold shiftedDen denominator; positivity
  have dr (t : ℝ) : HasDerivAt (shiftedDen d) (j t*(d t+t*deriv d t)/shiftedDen d t) t := by
    have H := ((jD t).pow 2).const_add 1
    convert H.sqrt (by positivity : 1+j t^2≠0) using 1
    · rfl
    · have eq : shiftedDen d t = Real.sqrt (1+j t^2) := by rfl
      rw [eq]; field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0<1+j t^2)]
      simp only [Pi.pow_apply,Nat.cast_ofNat]; ring
  have R0 : shiftedDen d 0=1 := by simp [shiftedDen,denominator]
  have j0 : j 0=0 := by simp [j]
  refine ⟨R0,by rw [(dr 0).deriv,j0]; simp,?_⟩
  have DD := (hd.differentiable_deriv_two 0).hasDerivAt
  have B := ((hd.differentiable (by decide) 0).hasDerivAt).add ((hasDerivAt_id (0:ℝ)).mul DD)
  have H := (((jD 0).mul B).div (dr 0) (DP 0).ne').deriv
  rw [funext fun t ↦ (dr t).deriv]
  convert H using 1
  · rfl
  · simp [j0,R0,d0]

/-- The actual second derivative of the complete speed expression when
round curve, normal profile and tangent direction vary jointly. -/
theorem variable_speed_jet (a d : ℝ→ℝ) (ha : ContDiff ℝ 2 a) (hd : ContDiff ℝ 2 d)
    (a0 : a 0=0) (d0 : d 0=0) (h k : ℝ) :
    let L (t : ℝ) := Real.exp (t*a t)*shiftedDen d t*trialSpeed h k t
    L 0=1 ∧ deriv L 0=0 ∧ deriv (deriv L) 0=2*deriv a 0+k^2-h^2 := by
  let A (t : ℝ) := Real.exp (t*a t)
  let B (t : ℝ) := shiftedDen d t
  let C := trialSpeed h k
  have AJ (t : ℝ) : HasDerivAt A (A t*(a t+t*deriv a t)) t := by
    simpa [A,id] using ((hasDerivAt_id t).mul ((ha.differentiable (by decide) t).hasDerivAt)).exp
  have Ac : ContDiff ℝ 2 A := (contDiff_id.mul ha).exp
  have Bc : ContDiff ℝ 2 B := by
    unfold B shiftedDen denominator
    apply (show ContDiff ℝ 2 (fun t : ℝ => 1+(t*d t)^2) by fun_prop).sqrt
    intro t; positivity
  have Cc : ContDiff ℝ 2 C := by
    unfold C trialSpeed
    have H : ContDiff ℝ 2 (fun t : ℝ => 1+(t*h)^2+(t*k)^2) := by fun_prop
    exact (H.sqrt (fun _ => by positivity)).div (by fun_prop) (fun _ => by positivity)
  have AD (t : ℝ) := (Ac.differentiable (by decide) t).hasDerivAt
  have BD (t : ℝ) := (Bc.differentiable (by decide) t).hasDerivAt
  have CD (t : ℝ) := (Cc.differentiable (by decide) t).hasDerivAt
  have AD' := (Ac.differentiable_deriv_two 0).hasDerivAt
  have BD' := (Bc.differentiable_deriv_two 0).hasDerivAt
  have CD' := (Cc.differentiable_deriv_two 0).hasDerivAt
  have A0 : A 0=1 := by simp [A]
  have A1 : deriv A 0=0 := by rw [(AJ 0).deriv,A0,a0];simp
  have A2 : deriv (deriv A) 0=2*deriv a 0 := by
    have hh := ((ha.differentiable (by decide) 0).hasDerivAt).add ((hasDerivAt_id (0:ℝ)).mul (ha.differentiable_deriv_two 0).hasDerivAt)
    have ee := ((AJ 0).mul hh).deriv
    rw [funext fun t ↦ (AJ t).deriv]
    convert ee using 1
    · rfl
    · simp [A0,a0];ring
  obtain ⟨B0,B1,B2⟩ : B 0=1 ∧ deriv B 0=0 ∧ deriv (deriv B) 0=0 := shiftedDen_jet d hd d0
  obtain ⟨C1,C2⟩ : deriv C 0=0 ∧ deriv (deriv C) 0=k^2-h^2 := trialSpeed_jet h k
  have C0 : C 0=1 := trialSpeed_zero h k
  change A 0*B 0*C 0=1 ∧ deriv (fun t ↦ A t*B t*C t) 0=0 ∧ _
  have D (t : ℝ) : deriv (fun x ↦ A x*B x*C x) t=(deriv A t*B t+A t*deriv B t)*C t+(A t*B t)*deriv C t :=
    (((AD t).mul (BD t)).mul (CD t)).deriv
  refine ⟨by rw [A0,B0,C0];ring,by rw [D,A0,A1,B0,B1,C0,C1];ring,?_⟩
  have e := ((((AD'.mul (BD 0)).add ((AD 0).mul BD')).mul (CD 0)).add (((AD 0).mul (BD 0)).mul CD')).deriv
  rw [funext D]
  convert e using 1
  simp only [Pi.mul_apply,Pi.add_apply,A0,A1,A2,B0,B1,B2,C0,C1,C2];ring

end
end KiwiLean.S0002.PhysicalFourier
