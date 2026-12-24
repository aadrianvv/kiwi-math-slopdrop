# S0002 negative endpoint second-stage continuation

Work in progress; TrialParameterGeometry compiled strictly. Other source here is not yet a full verified result.

## KiwiLean/S0002/NegativeTrialFrame.lean
```lean
import KiwiLean.S0002.NegativeRDirection
import KiwiLean.S0002.EuclideanOrbit
import KiwiLean.S0002.TrialGeometry
import KiwiLean.S0002.StereographicFrame
import Mathlib.Data.Fin.VecNotation

/-! Concrete orthonormal equator for the quartic negative direction. -/
namespace KiwiLean.S0002.PhysicalFourier.NegativeTrial
noncomputable section
open Real _root_.KiwiLean.S0002.StereographicFrame _root_.KiwiLean.S0002.Perturbation _root_.KiwiLean.S0002.NegativeRDirection
open scoped InnerProductSpace

def e : E := xyz.symm ![ea,-ea,0]
def g : E := xyz.symm ![eb,eb,-2*eb]
def n : E := xyz.symm normal

def q (x : E) : ℝ := quartic (xyz x)

theorem q_smooth (k : WithTop ℕ∞) : ContDiff ℝ k q := by unfold q quartic rIn; fun_prop

theorem q_deriv (x v : E) : fderiv ℝ q x v=fderiv ℝ quartic (xyz x) (xyz v) := by
  have H : Differentiable ℝ quartic := by unfold quartic rIn; fun_prop
  exact congrArg (fun L : E→L[ℝ] ℝ ↦ L v) (((H _).hasFDerivAt.comp x xyz.hasFDerivAt).fderiv)

private theorem inner_xyz (x y : E) : ⟪x,y⟫_ℝ=StereographicFrame.dot (xyz x) (xyz y) := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,StereographicFrame.dot,xyz,Real.inner_apply]; ring
private theorem squares' : ea^2=1/2 ∧ eb^2=1/6 ∧ en^2=1/3 := by norm_num [ea,eb,en,div_pow,Real.sq_sqrt]

theorem xyz_e : xyz e= ![ea,-ea,0] := xyz.apply_symm_apply _
theorem xyz_g : xyz g= ![eb,eb,-2*eb] := xyz.apply_symm_apply _
theorem xyz_n : xyz n=normal := xyz.apply_symm_apply _

theorem eu : ‖e‖=1 := by
  have H := inner_xyz e e
  rw [real_inner_self_eq_norm_sq,xyz_e] at H
  simp [StereographicFrame.dot] at H
  nlinarith only [H,squares'.1,norm_nonneg e]
theorem gu : ‖g‖=1 := by
  have H := inner_xyz g g
  rw [real_inner_self_eq_norm_sq,xyz_g] at H
  simp [StereographicFrame.dot] at H
  nlinarith only [H,squares'.2.1,norm_nonneg g]
theorem nu : ‖n‖=1 := by
  have H := inner_xyz n n
  rw [real_inner_self_eq_norm_sq,xyz_n] at H
  simp [StereographicFrame.dot,normal] at H
  nlinarith only [H,squares'.2.2,norm_nonneg n]
theorem eg : ⟪e,g⟫_ℝ=0 := by rw [inner_xyz,xyz_e,xyz_g]; simp [StereographicFrame.dot]; ring
theorem en0 : ⟪e,n⟫_ℝ=0 := by rw [inner_xyz,xyz_e,xyz_n]; simp [StereographicFrame.dot,normal]; ring
theorem gn : ⟪g,n⟫_ℝ=0 := by rw [inner_xyz,xyz_g,xyz_n]; simp [StereographicFrame.dot,normal]; ring

def b (t : ℝ) := orbitPoint e g t
def v (t : ℝ) := orbitVelocity e g t

theorem b_xyz (t : ℝ) : xyz (b t)=base t := by
  unfold b orbitPoint
  rw [map_add,map_smul,map_smul,xyz_e,xyz_g]
  funext i; fin_cases i <;> simp [base] <;> ring

theorem b_unit (t : ℝ) : ‖b t‖=1 := (orbit_unit e g eu gu eg t).1
theorem v_unit (t : ℝ) : ‖v t‖=1 := (orbit_unit e g eu gu eg t).2
theorem b_v (t : ℝ) : ⟪b t,v t⟫_ℝ=0 := by
  have ge : ⟪g,e⟫_ℝ=0 := (real_inner_comm ..).trans eg
  simp [b,v,orbitPoint,orbitVelocity,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,eu,gu,eg,ge];ring
theorem b_n (t : ℝ) : ⟪b t,n⟫_ℝ=0 := by simp [b,orbitPoint,inner_add_left,real_inner_smul_left,en0,gn]
theorem v_n (t : ℝ) : ⟪v t,n⟫_ℝ=0 := by simp [v,orbitVelocity,inner_add_left,real_inner_smul_left,en0,gn]

theorem on_b (t : ℝ) : q (b t)=1/4 := by rw [q,b_xyz]; exact actual_quartic t
theorem on_v (t : ℝ) : q (v t)=1/4 := by rw [←show b (t+π/2)=v t by simp [b,v]];exact on_b _
theorem dn_b (t : ℝ) : fderiv ℝ q (b t) n=Real.sqrt 2*Real.sin (3*t) := by
  rw [q_deriv,b_xyz,xyz_n];exact actual_normal_third_mode t
theorem dn_v (t : ℝ) : fderiv ℝ q (v t) n=Real.sqrt 2*Real.sin (3*(t+π/2)) := by
  rw [←show b (t+π/2)=v t by simp [b,v]];exact dn_b _
theorem tangent_derivative_zero (t : ℝ) : fderiv ℝ q (b t) (v t)=0 := by
  have D := (((q_smooth 1).differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt t (deriv_point e g t)
  change HasDerivAt (q ∘ b) _ t at D
  have C : q ∘ b=fun _ => (1/4:ℝ) := funext on_b
  rw [C] at D
  exact D.unique (hasDerivAt_const _ _)

#print axioms dn_b
#print axioms tangent_derivative_zero
end
end KiwiLean.S0002.PhysicalFourier.NegativeTrial

```

## KiwiLean/S0002/TrialParameterGeometry.lean
```lean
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

```

## KiwiLean/S0002/NegativeTrialJet.lean
```lean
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
theorem V_ne (t ε : ℝ) : V t ε≠0 := norm_ne_zero_iff.mpr (by rw [V_norm]; exact (trialSpeed_pos _ _ _).ne')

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
  have J0 : HasDerivAt (fun ε : ℝ ↦ ε*D t ε) 0 0 := by simpa [D0] using J
  have R := (((J0.pow 2).const_add 1).sqrt (by norm_num : (1:ℝ)+(0*D t 0)^2≠0))
  have R0 : HasDerivAt (shiftedDen (D t)) 0 0 := by convert R using 1 <;> simp [shiftedDen,denominator]
  have W := ((R0.inv (by simp [shiftedDen,denominator])).smul ((Zjet t).add (J0.smul (Ujet t))))
  convert W using 1
  · rfl
  · simp [shiftedDen,denominator,D0]

theorem A_derivative (t : ℝ) : deriv (A t) 0=(η t)*(Real.sqrt 2*Real.sin (3*t))-(η' t)*(Real.sqrt 2*Real.sin (3*(t+π/2))) := by
  have d := (q_smooth 1).differentiable (by decide)
  have X := ((d _).hasFDerivAt.comp_hasDerivAt 0 (Ujet t)).sub ((d _).hasFDerivAt.comp_hasDerivAt 0 (Yjet t))
  rw [show A t=(fun ε ↦ q (U t ε)-q (Y t ε)) by rfl,X.deriv,U0,Y0,map_smul,map_smul,dn_b,dn_v];rfl

theorem A_smooth (t : ℝ) : ContDiff ℝ 2 (A t) := by
  obtain ⟨U2,Z2,D2⟩ := smooth_t t
  have J : ContDiff ℝ 2 (fun ε : ℝ ↦ ε*D t ε) := contDiff_id.mul D2
  have den : ContDiff ℝ 2 (shiftedDen (D t)) := (show ContDiff ℝ 2 (fun ε : ℝ => 1+(ε*D t ε)^2) by fun_prop).sqrt (fun _ => by positivity)
  have Y2 : ContDiff ℝ 2 (Y t) := (den.inv (fun x => by unfold shiftedDen denominator; positivity)).smul (Z2.add (J.smul U2))
  exact ((q_smooth 2).comp U2).sub ((q_smooth 2).comp Y2)

theorem density_jet (t : ℝ) : density t 0=1 ∧ deriv (density t) 0=0 ∧
  deriv (deriv (density t)) 0=2*((η t)*(Real.sqrt 2*Real.sin (3*t))-(η' t)*(Real.sqrt 2*Real.sin (3*(t+π/2))))+(η' t)^2-(η t)^2 := by
  have H := variable_speed_jet (A t) (D t) (A_smooth t) (smooth_t t).2.2 (A0 t) (D0 t) (η t) (η' t)
  simpa only [density,A_derivative] using H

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

```

## KiwiLean/S0002/NegativeTrialIntegral.lean
```lean
import KiwiLean.S0002.NegativeTrialJet
import KiwiLean.S0002.UniformSpeedJet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Integrals

/-! Integrate the exact second-order mixed speed jet of the concrete
quartic normal graph and use a genuine uniform Taylor remainder. -/
namespace KiwiLean.S0002.PhysicalFourier.NegativeTrial
noncomputable section
open Real Set MeasureTheory
open _root_.KiwiLean.S0002.Pullback
open scoped ContDiff Interval

theorem density_second (t : ℝ) : deriv (deriv (density t)) 0 = -2+(1/2)*Real.cos (6*t) := by
  rw [(density_jet t).2.2]
  have T : Real.sin (3*(t+π/2)) = -Real.cos (3*t) := by
    rw [show 3*(t+π/2)=3*t+3*π/2 by ring,Real.sin_add]
    rw [show 3*π/2=π+π/2 by ring,Real.sin_add,Real.cos_add]
    simp
  rw [T]
  unfold η η'
  have r := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have s := Real.sin_sq_add_cos_sq (3*t)
  have co : Real.cos (6*t)=Real.cos (3*t)^2-Real.sin (3*t)^2 := by rw [show 6*t=2*(3*t) by ring,Real.cos_two_mul]; nlinarith [s]
  rw [co]
  nlinarith [r,s,congrArg (fun x:ℝ=>x*Real.sin (3*t)^2) r,congrArg (fun x:ℝ=>x*Real.cos (3*t)^2) r]

theorem integral_density_second : (∫ t in (0:ℝ)..2*π,deriv (deriv (density t)) 0)= -4*π := by
  simp_rw [density_second]
  have H (t : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (6*x)/6) (Real.cos (6*t)) t := by
    convert (((hasDerivAt_id t).const_mul 6).sin.div_const 6) using 1
    · rfl
    · simp [id];ring
  have co : (∫ t in (0:ℝ)..2*π,Real.cos (6*t))=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x) (by fun_prop)]
    rw [show 6*(2*π)=12*π by ring]; norm_num [Real.sin_nat_mul_pi]
  rw [intervalIntegral.integral_add intervalIntegrable_const (by fun_prop),intervalIntegral.integral_const_mul,co,intervalIntegral.integral_const,smul_eq_mul]
  ring

/-- A joint C³ density bound suffices for the actual strict negative
endpoint. The parameter family here is the explicit trial speed above. -/
theorem negative_length_from_joint_smooth
    (hs : ContDiff ℝ 3 (fun p : ℝ×ℝ => density p.2 p.1)) :
    ∃ δ>0, ∀ ε : ℝ, 0<|ε| → |ε|<δ →
      (∫ t in (0:ℝ)..2*π,gauge q ε (deriv (fun x ↦ radial q ε (U x ε)) t)) < 2*π := by
  obtain ⟨C,hC,H⟩ := compact_slice_taylor (Icc (0:ℝ) (2*π)) isCompact_Icc (fun p : ℝ×ℝ => density p.2 p.1) hs
  let δ := min (1:ℝ) (1/(2*(C+1)))
  have dpos : 0<δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ,dpos,?_⟩
  intro ε hp he
  have hm : |ε|≤1 := he.le.trans (min_le_left _ _)
  have coef : C*|ε|<1 := by
    have B := (le_div_iff₀ (by positivity : 0<2*(C+1))).mp (he.le.trans (min_le_right _ _))
    nlinarith [abs_nonneg ε]
  have pt (t : ℝ) (ht : t∈Icc 0 (2*π)) : density t ε ≤ 1+ε^2/2*deriv (deriv (density t)) 0+C*|ε|^3 := by
    have h := H t ht ε (abs_le.mp hm)
    have jet := density_jet t
    rw [jet.1,jet.2.1,show iteratedDeriv 2 (density t) 0=deriv (deriv (density t)) 0 by rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]] at h
    linarith [(abs_le.mp h).2]
  have ci : Continuous (fun t ↦ density t ε) := hs.continuous.comp (continuous_const.prodMk continuous_id)
  have cj : Continuous (fun t ↦ deriv (deriv (density t)) 0) := by simp_rw [density_second]; fun_prop
  have N : (0:ℝ)≤2*π := by positivity
  have J := intervalIntegral.integral_mono_on N (ci.intervalIntegrable _ _)
      (((continuous_const.add (continuous_const.mul cj)).add continuous_const).intervalIntegrable _ _) pt
  rw [intervalIntegral.integral_add ((continuous_const.add (continuous_const.mul cj)).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_add intervalIntegrable_const ((continuous_const.mul cj).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    integral_density_second,intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul] at J
  simp_rw [density_actual]
  have hε : 0<ε^2 := sq_pos_of_ne_zero (abs_pos.mp hp)
  have B : C*|ε|^3<ε^2 := by
    rw [pow_succ,abs_pow,abs_of_nonneg (sq_nonneg ε)]
    nlinarith [mul_lt_mul_of_pos_right coef hε]
  nlinarith [J,mul_lt_mul_of_pos_left B (show 0<2*π by positivity),pi_pos]

#print axioms negative_length_from_joint_smooth
end
end KiwiLean.S0002.PhysicalFourier.NegativeTrial

```

## KiwiLean/S0002/NegativeTrialSmooth.lean
```lean
import KiwiLean.S0002.NegativeTrialJet

/-! Joint smoothness in the actual small parameter and circle angle;
all square-root denominators are strictly positive globally. -/
namespace KiwiLean.S0002.PhysicalFourier.NegativeTrial
noncomputable section
open Real NormedSpace
open _root_.KiwiLean.S0002.Pullback
open scoped ContDiff

theorem density_joint_smooth : ContDiff ℝ 3 (fun p : ℝ×ℝ => density p.2 p.1) := by
  let j (p : ℝ×ℝ) := p.1*η p.2
  let k (p : ℝ×ℝ) := p.1*η' p.2
  have jS : ContDiff ℝ 3 j := by unfold j η;fun_prop
  have kS : ContDiff ℝ 3 k := by unfold k η';fun_prop
  let den (p : ℝ×ℝ) := trialDen (η p.2) p.1
  have denS : ContDiff ℝ 3 den := (show ContDiff ℝ 3 (fun p : ℝ×ℝ => 1+j p ^2) by fun_prop).sqrt (fun _ => by positivity)
  have dn (p : ℝ×ℝ) : den p≠0 := (trialDen_pos _ _).ne'
  have di := denS.inv dn
  let speed (p : ℝ×ℝ) := trialSpeed (η p.2) (η' p.2) p.1
  have speedS : ContDiff ℝ 3 speed := by
    change ContDiff ℝ 3 (fun p : ℝ×ℝ => Real.sqrt (1+j p^2+k p^2)/(1+j p^2))
    exact ((show ContDiff ℝ 3 (fun p : ℝ×ℝ => 1+j p^2+k p^2) by fun_prop).sqrt (fun _ => by positivity)).div (by fun_prop) (fun _ => by positivity)
  have sn (p : ℝ×ℝ) : speed p≠0 := (trialSpeed_pos _ _ _).ne'
  have bS : ContDiff ℝ 3 (fun p : ℝ×ℝ => b p.2) := by unfold b orbitPoint; fun_prop
  have vS : ContDiff ℝ 3 (fun p : ℝ×ℝ => v p.2) := by unfold v orbitVelocity; fun_prop
  have Us : ContDiff ℝ 3 (fun p : ℝ×ℝ => U p.2 p.1) := by
    change ContDiff ℝ 3 (fun p : ℝ×ℝ => (den p)⁻¹ • (b p.2+j p • n))
    exact di.smul (bS.add (jS.smul contDiff_const))
  have Vs : ContDiff ℝ 3 (fun p : ℝ×ℝ => V p.2 p.1) := by
    change ContDiff ℝ 3 (fun p : ℝ×ℝ => (den p)⁻¹ • v p.2 + (k p/(den p)^3) • n - ((p.1^2*η p.2*η' p.2)/(den p)^3) • b p.2)
    have d3 := denS.pow 3
    have numer : ContDiff ℝ 3 (fun p : ℝ×ℝ => p.1^2*η p.2*η' p.2) := by unfold η η';fun_prop
    exact ((di.smul vS).add ((kS.div d3 (fun p => pow_ne_zero _ (dn p))).smul contDiff_const)).sub ((numer.div d3 (fun p => pow_ne_zero _ (dn p))).smul bS)
  have Zs : ContDiff ℝ 3 (fun p : ℝ×ℝ => Z p.2 p.1) := (speedS.inv sn).smul Vs
  have Ds : ContDiff ℝ 3 (fun p : ℝ×ℝ => D p.2 p.1) := (((q_smooth 4).fderiv_right (m:=3) (by decide)).comp Us).clm_apply Zs
  let J (p : ℝ×ℝ) := p.1*D p.2 p.1
  have Js : ContDiff ℝ 3 J := contDiff_fst.mul Ds
  let R (p : ℝ×ℝ) := shiftedDen (D p.2) p.1
  have Rs : ContDiff ℝ 3 R := (show ContDiff ℝ 3 (fun p : ℝ×ℝ => 1+(J p)^2) by fun_prop).sqrt (fun _ => by positivity)
  have Rn (p : ℝ×ℝ) : R p≠0 := by unfold R shiftedDen denominator; positivity
  have Ys : ContDiff ℝ 3 (fun p : ℝ×ℝ => Y p.2 p.1) := (Rs.inv Rn).smul (Zs.add (Js.smul Us))
  have As : ContDiff ℝ 3 (fun p : ℝ×ℝ => A p.2 p.1) := ((q_smooth 3).comp Us).sub ((q_smooth 3).comp Ys)
  exact ((contDiff_fst.mul As).exp.mul Rs).mul speedS

#print axioms density_joint_smooth
end
end KiwiLean.S0002.PhysicalFourier.NegativeTrial

```

## KiwiLean/S0002/SmoothPathUpper.lean
```lean
import KiwiLean.S0002.GaugeLengthUpper
import KiwiLean.S0002.AntipodalExtension
import KiwiLean.S0002.RadialPullback

/-! Not every trial path has constant round speed. This separate genuine
upper bound works for every smooth unit-sphere antiperiodic trial. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real Set MeasureTheory NormedSpace Metric
open _root_.KiwiLean.S0002.Pullback GaugeMetric
open scoped NNReal ENNReal Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem smooth_path_upper (N : AddGroupNorm E) (F : E→ℝ) (ε : ℝ)
    (hF : ContDiff ℝ 1 F) (even : ∀ x,F (-x)=F x) (eqN : ∀ x,N x=Pullback.gauge F ε x)
    (hom : ∀ r : ℝ,∀ x : E,N (r • x)=|r| * N x)
    {K : ℝ≥0} (up : ∀ x : E,N x≤K*‖x‖)
    (unit : ∀ x : E,‖x‖=1→N (radial F ε x)=1)
    (u : ℝ→E) (us : ContDiff ℝ 1 u) (uu : ∀ t,‖u t‖=1) (ua : Function.Antiperiodic u π) :
    ∃ w : ℝ→Space N, ContinuousOn w (Icc 0 π) ∧ BoundedVariationOn w (Icc 0 π) ∧
      (∀t∈Icc 0 π,N (toRound N (w t))=1) ∧ w π = -w 0 ∧
      2*(eVariationOn w (Icc 0 π)).toReal ≤ ∫ t in (0:ℝ)..2*π,Pullback.gauge F ε (deriv (fun x ↦ radial F ε (u x)) t) := by
  let P := toPhysical N ∘ radial F ε
  let w := P ∘ u
  have hs : ContDiff ℝ 1 (radial F ε) := (contDiff_const.mul hF).exp.smul contDiff_id
  obtain ⟨C,lv⟩ := (hs.comp us).contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_Icc (0:ℝ) (2*π)) isCompact_Icc
  have lp : LipschitzWith K (toPhysical N) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y; rw [physical_dist,dist_eq_norm]; exact up _
  have lw := lp.comp_lipschitzOnWith lv
  have small : Icc (0:ℝ) π ⊆ Icc 0 (2*π) := Icc_subset_Icc le_rfl (by linarith [pi_pos])
  have wlip := lw.mono small
  have bvId : BoundedVariationOn (id : ℝ→ℝ) (Icc 0 π) := (monotone_id.monotoneOn (Icc 0 π)).boundedVariationOn (C:=π) (fun x hx ↦ by simpa [abs_of_nonneg hx.1] using hx.2)
  have wBV : BoundedVariationOn w (Icc 0 π) := wlip.comp_boundedVariationOn (fun _ hx ↦ hx) bvId
  refine ⟨w,wlip.continuousOn,wBV,?_,?_,?_⟩
  · intro t ht; change N (toRound N (toPhysical N (radial F ε (u t))))=1
    rw [toRound_toPhysical];exact unit _ (uu t)
  · have H := ua 0
    rw [zero_add] at H
    change P (u π)= -P (u 0)
    rw [H]; simp [P,radial,even,smul_neg,toPhysical];rfl
  have Pe : ∀x y : E,edist (P (-x)) (P (-y))=edist (P x) (P y) := by
    intro x y
    have E (z : E) : P (-z)= -P z := by simp [P,radial,even,smul_neg,toPhysical];rfl
    rw [E,E,edist_dist,edist_dist,dist_neg_neg]
  have ehalf : u π = -u 0 := by simpa using ua 0
  have sub : EqOn (alternating pi_pos u) u (Icc 0 (2*π)) := by
    intro t ht
    by_cases h : t≤π
    · exact alternating_first pi_pos u ehalf ⟨ht.1,h⟩
    · have h' := alternating_second pi_pos u ehalf ⟨(le_of_not_ge h),ht.2⟩
      rw [h']; have H := ua (t-π); rw [sub_add_cancel] at H; exact H.symm
  have V := alternating_variation pi_pos u ehalf P Pe
  rw [eVariationOn.congr sub.comp_left] at V
  have B := physical_variation_le_integral N hom up (by positivity : 0≤2*π) lv
  have I : 0 ≤ (∫ t in (0:ℝ)..2*π,Pullback.gauge F ε (deriv (fun x ↦ radial F ε (u x)) t)) := intervalIntegral.integral_nonneg (by positivity) (fun _ _ ↦ by unfold Pullback.gauge; positivity)
  simp only [eqN] at B
  change eVariationOn w (Icc 0 (2*π)) ≤ ENNReal.ofReal _ at B
  rw [V] at B
  have T := ENNReal.toReal_mono ENNReal.ofReal_ne_top B
  rw [ENNReal.toReal_ofReal I,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at T
  exact T

#print axioms smooth_path_upper
end
end KiwiLean.S0002.Arclength

```
