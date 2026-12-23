import KiwiLean.S0002.NegativeTrialJet
import KiwiLean.S0002.UniformSpeedJet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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
  have cc : Continuous (fun t : ℝ => Real.cos (6*t)) := by fun_prop
  have co : Real.cos (6*t)=Real.cos (3*t)^2-Real.sin (3*t)^2 := by rw [show 6*t=2*(3*t) by ring,Real.cos_two_mul]; nlinarith [s]
  rw [co]
  nlinarith [r,s,congrArg (fun x:ℝ=>x*Real.sin (3*t)^2) r,congrArg (fun x:ℝ=>x*Real.cos (3*t)^2) r]

theorem integral_density_second : (∫ t in (0:ℝ)..2*π,deriv (deriv (density t)) 0)= -4*π := by
  simp_rw [density_second]
  have H (t : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (6*x)/6) (Real.cos (6*t)) t := by
    convert (((hasDerivAt_id t).const_mul 6).sin.div_const 6) using 1
    · rfl
    · simp [id]
  have cc : Continuous (fun t : ℝ => Real.cos (6*t)) := by fun_prop
  have co : (∫ t in (0:ℝ)..2*π,Real.cos (6*t))=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x) (cc.intervalIntegrable _ _)]
    have H12 : 6*(2*π)=((12:ℕ):ℝ)*π := by norm_num;ring
    rw [H12,Real.sin_nat_mul_pi]; norm_num
  calc
    _ = (∫ _t in (0:ℝ)..2*π,(-2:ℝ))+(∫ t in (0:ℝ)..2*π,(1/2:ℝ)*Real.cos (6*t)) := intervalIntegral.integral_add intervalIntegrable_const ((cc.const_mul (1/2:ℝ)).intervalIntegrable _ _)
    _ = _ := by rw [intervalIntegral.integral_const_mul,co,intervalIntegral.integral_const,smul_eq_mul];ring

/-- A joint C³ density bound suffices for the actual strict negative
endpoint. The parameter family here is the explicit trial speed above. -/
theorem negative_length_from_joint_smooth
    (hs : ContDiff ℝ 3 (fun p : ℝ×ℝ => density p.2 p.1)) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
      (∫ t in (0:ℝ)..2*π,Pullback.gauge q ε (deriv (fun x ↦ radial q ε (U x ε)) t)) < 2*π := by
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
    change |density t ε-(density t 0+ε*deriv (density t) 0+ε^2/2*iteratedDeriv 2 (density t) 0)|≤C*|ε|^3 at h
    have jet := density_jet t
    have eq : iteratedDeriv 2 (density t) 0=deriv (deriv (density t)) 0 := by rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
    rw [jet.1,jet.2.1,eq] at h
    linarith [(abs_le.mp h).2]
  have ci : Continuous (fun t ↦ density t ε) := hs.continuous.comp (continuous_const.prodMk continuous_id)
  have cj : Continuous (fun t ↦ deriv (deriv (density t)) 0) := by simp_rw [density_second]; fun_prop
  have N : (0:ℝ)≤2*π := by positivity
  have int1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 (2*π) := intervalIntegrable_const
  have int2 : IntervalIntegrable (fun t : ℝ => ε^2/2*deriv (deriv (density t)) 0) volume 0 (2*π) := (cj.const_mul _).intervalIntegrable _ _
  have int3 : IntervalIntegrable (fun _ : ℝ => C*|ε|^3) volume 0 (2*π) := intervalIntegrable_const
  have intB : IntervalIntegrable (fun t : ℝ => 1+ε^2/2*deriv (deriv (density t)) 0+C*|ε|^3) volume 0 (2*π) := (int1.add int2).add int3
  have J := intervalIntegral.integral_mono_on N (ci.intervalIntegrable (μ:=volume) _ _) intB pt
  have intEq : (∫ t in (0:ℝ)..2*π,1+ε^2/2*deriv (deriv (density t)) 0+C*|ε|^3)=2*π-2*π*ε^2+2*π*C*|ε|^3 := by
    calc
      _ = (∫ t in (0:ℝ)..2*π,1+ε^2/2*deriv (deriv (density t)) 0)+(∫ _t in (0:ℝ)..2*π,C*|ε|^3) := intervalIntegral.integral_add (int1.add int2) int3
      _ = ((∫ _t in (0:ℝ)..2*π,(1:ℝ))+(∫ t in (0:ℝ)..2*π,ε^2/2*deriv (deriv (density t)) 0))+(∫ _t in (0:ℝ)..2*π,C*|ε|^3) := by
        congr 1
        exact intervalIntegral.integral_add int1 int2
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_density_second,intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul];ring
  rw [intEq] at J
  simp_rw [density_actual]
  have hε : 0<ε^2 := sq_pos_of_ne_zero (abs_pos.mp hp)
  have B : C * |ε|^3 < ε^2 := by
    rw [show |ε|^3 = |ε| * ε^2 by rw [pow_succ,sq_abs];ring]
    rw [←mul_assoc]
    exact (mul_lt_mul_of_pos_right coef hε).trans_eq (one_mul _)
  nlinarith [J,mul_lt_mul_of_pos_left B (show 0<2*π by positivity),pi_pos]

#print axioms negative_length_from_joint_smooth
end
end KiwiLean.S0002.PhysicalFourier.NegativeTrial
