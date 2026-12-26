import KiwiLean.R404.DriveRootMob

/-! An explicit increasing lift of the boundary map under a change
of physical root. The lift and its endpoints depend continuously on
the observer and the starting direction. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric Boundary
namespace Recenter

open SC TileDomain.Mapping
open scoped ComplexConjugate
variable {a z d : ℂ}

def lift (a d : ℂ) (t : ℝ) :=
  t + phase a (d*direction t) - phase a d

theorem lift_zero (a d : ℂ) : lift a d 0 = 0 := by
  simp only [lift,dir_zero,mul_one,zero_add,sub_self]

theorem lift_turn (a d : ℂ) : lift a d (2*π) = 2*π := by
  have one : direction (2*π) = 1 := by simpa [dir_zero] using Boundary.periodic 0
  rw [lift,one,mul_one,add_sub_cancel_right]

theorem unit_turn (unit : ‖d‖ = 1) (t : ℝ) : ‖d*direction t‖ = 1 := by
  rw [norm_mul,unit,Boundary.unit,mul_one]

theorem lift_eval (small : ‖a‖ < 1) (unit : ‖d‖ = 1) (t : ℝ) :
    mob a (d*direction t) = mob a d * direction (lift a d t) := by
  rw [circle small (unit_turn unit t),circle small unit,mul_assoc d (direction t),
    mul_assoc,← dir_add,← dir_add,show phase a d + lift a d t =
      t+phase a (d*direction t) by unfold lift;ring]

theorem lift_cont (small : ‖a‖ < 1) (unit : ‖d‖ = 1) :
    Continuous (lift a d) := by
  have c : Continuous direction := continuous_circleMap _ _
  have ok : Continuous (fun t => Complex.arg (1-conj a*(d*direction t))) :=
    Complex.continuousOn_arg.comp_continuous (by fun_prop)
      (fun t => slit small (unit_turn unit t).le)
  exact (continuous_id.add (continuous_const.mul ok)).sub continuous_const

theorem lift_mono (small : ‖a‖ < 1) (unit : ‖d‖ = 1) :
    StrictMonoOn (lift a d) (Icc 0 (2*π)) := by
  apply ContinuousOn.strictMonoOn_of_injOn_Icc two_pi_pos.le
    (by rw [lift_zero,lift_turn];exact two_pi_pos.le) (lift_cont small unit).continuousOn
  rintro s ⟨l,h⟩ t ⟨p,q⟩ eq
  have width : |s-t| < 2*π := by
    rw [abs_lt]
    constructor
    · by_contra! no
      have u : s = 0 := by linarith
      have v : t = 2*π := by linarith
      rw [u,v,lift_zero,lift_turn] at eq
      exact two_pi_pos.ne eq
    by_contra! no
    have u : s = 2*π := by linarith
    have v : t = 0 := by linarith
    rw [u,v,lift_zero,lift_turn] at eq
    exact two_pi_pos.ne' eq
  apply turn_injective width
  have same : mob a (d*direction s) = mob a (d*direction t) := by
    rw [lift_eval small unit,lift_eval small unit,eq]
  have e := congrArg (mob (-a)) same
  rw [mob_back small (unit_turn unit _).le,mob_back small (unit_turn unit _).le] at e
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)) e

theorem lift_range (small : ‖a‖ < 1) (unit : ‖d‖ = 1) {t : ℝ} (ht : t ∈ Ioc 0 (2*π)) :
    lift a d t ∈ Ioc 0 (2*π) := by
  have mono := lift_mono small unit
  have mem := Ioc_subset_Icc_self ht
  exact ⟨(lift_zero a d).symm.trans_lt (mono (left_mem_Icc.mpr two_pi_pos.le) mem ht.1),
    (mono.monotoneOn mem (right_mem_Icc.mpr two_pi_pos.le) ht.2).trans_eq (lift_turn a d)⟩

theorem lift_limit {a' d' : ℕ → ℂ} {t' : ℕ → ℝ} {t : ℝ}
    (small : ‖a‖ < 1) (unit : ‖d‖ = 1) (ta : Tendsto a' atTop (𝓝 a))
    (td : Tendsto d' atTop (𝓝 d)) (tt : Tendsto t' atTop (𝓝 t)) :
    Tendsto (fun n => lift (a' n) (d' n) (t' n)) atTop (𝓝 (lift a d t)) := by
  have arg {f : ℕ → ℂ} {w : ℂ} (lim : Tendsto f atTop (𝓝 w)) (hw : ‖w‖ = 1) :
      Tendsto (fun n => phase (a' n) (f n)) atTop (𝓝 (phase a w)) :=
    ((Complex.continuousAt_arg (slit small hw.le)).tendsto.comp
      ((((continuous_star.tendsto a).comp ta).mul lim).const_sub 1)).const_mul _
  exact (tt.add (arg (td.mul ((continuous_circleMap 0 1).continuousAt.tendsto.comp tt))
    (unit_turn unit t))).sub (arg td unit)

#print axioms lift_mono
#print axioms lift_limit

end Recenter

end
end KiwiLean.R404.Triangular.Drive
