import KiwiLean.S0002.TrialSpeedJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! True derivative of the moving position and unit velocity with respect
to the perturbation parameter, at zero. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real NormedSpace
open scoped InnerProductSpace

theorem trialDen_deriv_zero (h : ℝ) : HasDerivAt (trialDen h) 0 0 := by
  have T := (((hasDerivAt_id (0:ℝ)).mul_const h).pow 2).const_add 1
  convert T.sqrt (by norm_num : (1:ℝ)+(0*h)^2≠0) using 1
  · rfl
  · norm_num

theorem trialDen_zero (h : ℝ) : trialDen h 0=1 := by simp [trialDen]

theorem trialPoint_zero (b n : E) (h : ℝ) : trialPoint b n h 0=b := by simp [trialPoint,trialDen_zero]

theorem trialPoint_parameter (b n : E) (h : ℝ) :
  HasDerivAt (trialPoint b n h) (h • n) 0 := by
  have D := (trialDen_deriv_zero h).inv (trialDen_pos h 0).ne'
  have P := (hasDerivAt_const (0:ℝ) b).add (((hasDerivAt_id (0:ℝ)).mul_const h).smul_const n)
  convert (D.smul P) using 1
  · rfl
  · simp [trialDen_zero]

theorem trialVel_zero (b v n : E) (h k : ℝ) : trialVel b v n h k 0=v := by simp [trialVel,trialDen_zero]

theorem trialVel_parameter (b v n : E) (h k : ℝ) :
  HasDerivAt (trialVel b v n h k) (k • n) 0 := by
  have dd := trialDen_deriv_zero h
  have D := dd.inv (trialDen_pos h 0).ne'
  have D3 := dd.pow 3
  have A := D.smul_const v
  have B := (((hasDerivAt_id (0:ℝ)).mul_const k).div D3 (pow_ne_zero _ (trialDen_pos h 0).ne')).smul_const n
  have C := ((((hasDerivAt_id (0:ℝ)).pow 2).mul_const h).mul_const k).div D3 (pow_ne_zero _ (trialDen_pos h 0).ne')
  convert ((A.add B).sub (C.smul_const b)) using 1
  · rfl
  · simp [trialDen_zero]

def trialDirection (b v n : E) (h k ε : ℝ) := (trialSpeed h k ε)⁻¹ • trialVel b v n h k ε

theorem trialDirection_zero (b v n : E) (h k : ℝ) : trialDirection b v n h k 0=v := by simp [trialDirection,trialSpeed_zero,trialVel_zero]

theorem trialSpeed_smooth (h k : ℝ) : ContDiff ℝ 2 (trialSpeed h k) := by
  unfold trialSpeed
  exact ((show ContDiff ℝ 2 (fun t : ℝ => 1+(t*h)^2+(t*k)^2) by fun_prop).sqrt (fun _ => by positivity)).div (by fun_prop) (fun _ => by positivity)

theorem trialDirection_parameter (b v n : E) (h k : ℝ) :
  HasDerivAt (trialDirection b v n h k) (k • n) 0 := by
  have S := (trialSpeed_smooth h k).differentiable (by decide) 0
  have D := S.hasDerivAt
  rw [(trialSpeed_jet h k).1] at D
  have T := (D.inv (trialSpeed_pos h k 0).ne').smul (trialVel_parameter b v n h k)
  convert T using 1
  · rfl
  · simp [trialSpeed_zero]

theorem trialDirection_actual (b v n : E) (hb : ‖b‖=1) (hv : ‖v‖=1) (hn : ‖n‖=1)
    (hbv : ⟪b,v⟫_ℝ=0) (hbn : ⟪b,n⟫_ℝ=0) (hvn : ⟪v,n⟫_ℝ=0) (h k ε : ℝ) :
    trialDirection b v n h k ε=normalize (trialVel b v n h k ε) := by
  unfold trialDirection NormedSpace.normalize
  rw [trialSpeed_actual b v n hb hv hn hbv hbn hvn h k ε]

theorem parameter_smooth (b v n : E) (h k : ℝ) :
    ContDiff ℝ 2 (trialPoint b n h) ∧ ContDiff ℝ 2 (trialDirection b v n h k) := by
  have d : ContDiff ℝ 2 (trialDen h) := (show ContDiff ℝ 2 (fun t : ℝ => 1+(t*h)^2) by fun_prop).sqrt (fun _ => by positivity)
  have d3 := d.pow 3
  have dInv := d.inv (fun t => (trialDen_pos h t).ne')
  have T := trialSpeed_smooth h k
  have W := T.inv (fun t => (trialSpeed_pos h k t).ne')
  constructor
  · unfold trialPoint; exact dInv.smul (by fun_prop)
  · unfold trialDirection trialVel; apply W.smul
    exact ((dInv.smul contDiff_const).add (((show ContDiff ℝ 2 (fun t : ℝ => t*k) by fun_prop).div d3 (fun t => pow_ne_zero _ (trialDen_pos h t).ne')).smul contDiff_const)).sub
      (((show ContDiff ℝ 2 (fun t : ℝ => t^2*h*k) by fun_prop).div d3 (fun t => pow_ne_zero _ (trialDen_pos h t).ne')).smul contDiff_const)

end
end KiwiLean.S0002.PhysicalFourier
