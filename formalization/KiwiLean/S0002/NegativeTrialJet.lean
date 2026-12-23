import KiwiLean.S0002.NegativeTrialFrame
import KiwiLean.S0002.TrialParameterGeometry
import KiwiLean.S0002.TrialVariableJet

/-! Second-order integrand of the actual quartic trial curve. -/
namespace KiwiLean.S0002.PhysicalFourier.NegativeTrial
noncomputable section
open Real NormedSpace
open _root_.KiwiLean.S0002.Pullback
open scoped InnerProductSpace

def η (t : ℝ) := -Real.sqrt 2/2*Real.sin (3*t)
def η' (t : ℝ) := -Real.sqrt 2/2*3*Real.cos (3*t)
def U (t ε : ℝ) := trialPoint (b t) n (η t) ε
def V (t ε : ℝ) := trialVel (b t) (v t) n (η t) (η' t) ε
def Z (t ε : ℝ) := trialDirection (b t) (v t) n (η t) (η' t) ε
def D (t ε : ℝ) := fderiv ℝ q (U t ε) (Z t ε)
def Y (t ε : ℝ) := shiftedDirection (U t ε) (Z t ε) (D t ε) ε
def A (t ε : ℝ) := q (U t ε)-q (Y t ε)
def density (t ε : ℝ) := Real.exp (ε*A t ε)*shiftedDen (D t) ε*trialSpeed (η t) (η' t) ε

theorem η_derivative (t : ℝ) : HasDerivAt η (η' t) t := by
  convert (((hasDerivAt_id t).const_mul 3).sin.const_mul (-Real.sqrt 2/2)) using 1
  · rfl
  · simp [η'];ring

theorem u_derivative (t ε : ℝ) : HasDerivAt (fun x ↦ U x ε) (V t ε) t :=
  trial_velocity b η n ε t (v t) (η' t) (deriv_point e g t) (η_derivative t)

theorem U_unit (t ε : ℝ) : ‖U t ε‖=1 := trial_unit _ _ (b_unit t) nu (b_n t) _ _
theorem V_norm (t ε : ℝ) : ‖V t ε‖=trialSpeed (η t) (η' t) ε :=
  trialSpeed_actual _ _ _ (b_unit t) (v_unit t) nu (b_v t) (b_n t) (v_n t) _ _ _
theorem V_ne (t ε : ℝ) : V t ε≠0 := norm_ne_zero_iff.mp (by rw [V_norm]; exact (trialSpeed_pos _ _ _).ne')

theorem U0 (t : ℝ) : U t 0=b t := trialPoint_zero ..
theorem Z0 (t : ℝ) : Z t 0=v t := trialDirection_zero ..
theorem D0 (t : ℝ) : D t 0=0 := by unfold D; rw [U0,Z0,tangent_derivative_zero]
theorem Y0 (t : ℝ) : Y t 0=v t := by unfold Y shiftedDirection denominator; simp [Z0]
theorem A0 (t : ℝ) : A t 0=0 := by unfold A;rw [U0,Y0,on_b,on_v,sub_self]

theorem Ujet (t : ℝ) : HasDerivAt (U t) (η t • n) 0 := trialPoint_parameter ..
theorem Zjet (t : ℝ) : HasDerivAt (Z t) (η' t • n) 0 := trialDirection_parameter ..

theorem smooth_t (t : ℝ) : ContDiff ℝ 2 (U t) ∧ ContDiff ℝ 2 (Z t) ∧ ContDiff ℝ 2 (D t) := by
  obtain ⟨Us,Zs⟩ := parameter_smooth (b t) (v t) n (η t) (η' t)
  exact ⟨Us,Zs,(((q_smooth 3).fderiv_right (m:=2) (by decide)).comp Us).clm_apply Zs⟩

theorem Yjet (t : ℝ) : HasDerivAt (Y t) (η' t • n) 0 := by
  have ds := (smooth_t t).2.2
  have ds' := (ds.differentiable (by decide) 0).hasDerivAt
  have J := (hasDerivAt_id (0:ℝ)).mul ds'
  have J0 : HasDerivAt (fun ε : ℝ ↦ ε*D t ε) 0 0 := by
    convert J using 1
    · rfl
    · simp [D0]
  have R := (((J0.pow 2).const_add 1).sqrt (by norm_num : (1:ℝ)+(0*D t 0)^2≠0))
  have R0 : HasDerivAt (shiftedDen (D t)) 0 0 := by
    convert R using 1
    · rfl
    · norm_num
  have W := ((R0.inv (by simp [shiftedDen,denominator])).smul ((Zjet t).add (J0.smul (Ujet t))))
  convert W using 1
  · rfl
  · simp [shiftedDen,denominator,D0]

theorem A_derivative (t : ℝ) : deriv (A t) 0=(η t)*(Real.sqrt 2*Real.sin (3*t))-(η' t)*(Real.sqrt 2*Real.sin (3*(t+π/2))) := by
  have d := (q_smooth 1).differentiable (by decide)
  have X := ((d _).hasFDerivAt.comp_hasDerivAt 0 (Ujet t)).sub ((d _).hasFDerivAt.comp_hasDerivAt 0 (Yjet t))
  change HasDerivAt (A t) _ 0 at X
  rw [X.deriv,U0,Y0,map_smul,map_smul,dn_b,dn_v];rfl

theorem A_smooth (t : ℝ) : ContDiff ℝ 2 (A t) := by
  obtain ⟨U2,Z2,D2⟩ := smooth_t t
  have J : ContDiff ℝ 2 (fun ε : ℝ ↦ ε*D t ε) := contDiff_id.mul D2
  have den : ContDiff ℝ 2 (shiftedDen (D t)) := (show ContDiff ℝ 2 (fun ε : ℝ => 1+(ε*D t ε)^2) by fun_prop).sqrt (fun _ => by positivity)
  have Y2 : ContDiff ℝ 2 (Y t) := (den.inv (fun x => by unfold shiftedDen denominator; positivity)).smul (Z2.add (J.smul U2))
  exact ((q_smooth 2).comp U2).sub ((q_smooth 2).comp Y2)

theorem density_jet (t : ℝ) : density t 0=1 ∧ deriv (density t) 0=0 ∧
  deriv (deriv (density t)) 0=2*((η t)*(Real.sqrt 2*Real.sin (3*t))-(η' t)*(Real.sqrt 2*Real.sin (3*(t+π/2))))+(η' t)^2-(η t)^2 := by
  have H := variable_speed_jet (A t) (D t) (A_smooth t) (smooth_t t).2.2 (A0 t) (D0 t) (η t) (η' t)
  change density t 0=1 ∧ deriv (density t) 0=0 ∧ deriv (deriv (density t)) 0=2*deriv (A t) 0+(η' t)^2-(η t)^2 at H
  rw [A_derivative] at H
  exact H

theorem density_actual (t ε : ℝ) : gauge q ε (deriv (fun x ↦ radial q ε (U x ε)) t)=density t ε := by
  have H := physical_speed q ε (fun x ↦ U x ε) t (V t ε) (u_derivative t ε) (fun x ↦ U_unit x ε) (V_ne t ε) ((q_smooth 1).differentiable (by decide) _)
  dsimp only at H
  have P : normalize (V t ε)=Z t ε := (trialDirection_actual _ _ _ (b_unit t) (v_unit t) nu (b_v t) (b_n t) (v_n t) (η t) (η' t) ε).symm
  rw [V_norm,P] at H
  rw [H]
  unfold density A Y D unitSpeedFactor shiftedDen
  ring

#print axioms density_jet
#print axioms density_actual
end
end KiwiLean.S0002.PhysicalFourier.NegativeTrial
