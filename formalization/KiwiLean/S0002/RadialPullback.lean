import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The induced Minkowski speed of the actual radial image of an arbitrary
differentiable sphere curve. This is not a quotient metric and the tangent
is not restricted to the reference plane. -/
namespace KiwiLean.S0002.Pullback
noncomputable section
open Real NormedSpace
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gauge (F : E→ℝ) (ε : ℝ) (x : E) := ‖x‖*Real.exp (-ε*F (normalize x))
def radial (F : E→ℝ) (ε : ℝ) (x : E) := Real.exp (ε*F x) • x
def denominator (d ε : ℝ) := Real.sqrt (1+(ε*d)^2)
def shiftedDirection (u z : E) (d ε : ℝ) := (denominator d ε)⁻¹ • (z+(ε*d) • u)
def unitSpeedFactor (F : E→ℝ) (u z : E) (d ε : ℝ) :=
  Real.exp (ε*(F u-F (shiftedDirection u z d ε))) * denominator d ε

theorem gauge_smul_pos (F : E→ℝ) (ε : ℝ) {a : ℝ} (ha : 0<a) (x : E) :
    gauge F ε (a • x)=a*gauge F ε x := by
  rw [gauge,gauge,norm_smul,Real.norm_eq_abs,abs_of_pos ha,normalize_smul_of_pos ha];ring

/-- Exact speed, with z an arbitrary round-unit tangent and d the directional
derivative of F supplied by the actual ambient differential in the corollary. -/
theorem gauge_radial_differential (F : E→ℝ) (u z : E)
    (hu : ‖u‖=1) (hz : ‖z‖=1) (ht : ⟪z,u⟫_ℝ=0) (d ε : ℝ) :
    gauge F ε (Real.exp (ε*F u) • (z+(ε*d) • u))=unitSpeedFactor F u z d ε := by
  have H : ‖z+(ε*d) • u‖^2=1+(ε*d)^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,ht,norm_smul,Real.norm_eq_abs,hz,hu,
      mul_one,sq_abs];ring
  have N : ‖z+(ε*d) • u‖=denominator d ε := by
    unfold denominator
    rw [←H,Real.sqrt_sq (norm_nonneg _)]
  rw [gauge_smul_pos _ _ (Real.exp_pos _) _,gauge,N,unitSpeedFactor]
  have D : normalize (z+(ε*d) • u)=shiftedDirection u z d ε := by rw [NormedSpace.normalize,N];rfl
  rw [D,show ε*(F u-F (shiftedDirection u z d ε))=ε*F u+ -ε*F (shiftedDirection u z d ε) by ring,Real.exp_add]
  ring

/-- Pullback equality on every differentiability point of a sphere curve,
using its actual derivative rather than assuming a normal graph. -/
theorem physical_speed (F : E→ℝ) (ε : ℝ) (c : ℝ→E) (t : ℝ) (v : E)
    (hc : HasDerivAt c v t) (hunit : ∀ t,‖c t‖=1) (hv : v≠0)
    (hF : DifferentiableAt ℝ F (c t)) :
    let z := normalize v
    let d := fderiv ℝ F (c t) z
    gauge F ε (deriv (fun s ↦ radial F ε (c s)) t)=
      ‖v‖*unitSpeedFactor F (c t) z d ε := by
  let z := normalize v
  let d := fderiv ℝ F (c t) z
  have z1 : ‖z‖=1 := norm_normalize hv
  have vn := norm_pos_iff.mpr hv
  have vz : ‖v‖ • z=v := norm_smul_normalize v
  have zper : ⟪z,c t⟫_ℝ=0 := by
    have cp : (fun s ↦ ⟪c s,c s⟫_ℝ)=(fun _ ↦ (1:ℝ)) := by
      funext s; rw [real_inner_self_eq_norm_sq,hunit];norm_num
    have eq := (hc.inner ℝ hc).deriv
    rw [cp,deriv_const,real_inner_comm (c t) v] at eq
    have h : ⟪v,c t⟫_ℝ=0 := by
      calc ⟪v,c t⟫_ℝ = ⟪c t,v⟫_ℝ := real_inner_comm _ _
           _ = 0 := by linarith
    dsimp [z,NormedSpace.normalize];rw [real_inner_smul_left,h,mul_zero]
  have de : fderiv ℝ F (c t) v=‖v‖*d := by
    conv_lhs => arg 2; rw [←vz]
    rw [map_smul];rfl
  have H := ((hF.hasFDerivAt.comp_hasDerivAt t hc).const_mul ε).exp.smul hc
  change gauge F ε (deriv (fun s ↦ Real.exp (ε*F (c s)) • c s) t)=_
  have HD : deriv (fun s ↦ Real.exp (ε*F (c s)) • c s) t =
      Real.exp (ε*F (c t)) • v + (Real.exp (ε*F (c t))*(ε*(fderiv ℝ F (c t) v))) • c t := H.deriv
  rw [HD,de]
  have eq : Real.exp (ε*F (c t)) • v +
      (Real.exp (ε*F (c t))*(ε*(‖v‖*d))) • c t =
        ‖v‖ • (Real.exp (ε*F (c t)) • (z+(ε*d) • c t)) := by
    rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul]
    congr 1
    · calc
        Real.exp (ε*F (c t)) • v = Real.exp (ε*F (c t)) • (‖v‖ • z) :=
          congrArg (fun w : E ↦ Real.exp (ε*F (c t)) • w) vz.symm
        _ = _ := by simp only [smul_smul,mul_comm]
    · congr 1;ring
  rw [eq,gauge_smul_pos _ _ vn _,gauge_radial_differential F (c t) z (hunit t) z1 zper d ε]

/-- A genuine doubled sphere curve in constant round arclength. No
smoothness, constant perturbed speed, or minimum property is required. -/
structure RoundSpeedLoop (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  curve : ℝ→E
  ac : AbsolutelyContinuousOnInterval curve 0 (2*π)
  anti : Function.Antiperiodic curve π
  unit : ∀ t,‖curve t‖=1
  speed : ℝ
  pos : 0<speed
  speed_ae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc 0 (2*π)),‖deriv curve t‖=speed

/-- Literal integral of the induced, not quotient, Minkowski norm on the
physical radial image, defined for a doubled absolutely continuous path. -/
def inducedLength (F : E→ℝ) (ε : ℝ) (c : RoundSpeedLoop E) :=
    ∫ t in (0:ℝ)..2*π, gauge F ε (deriv (fun s ↦ radial F ε (c.curve s)) t)

theorem inducedLength_eq (F : E→ℝ) (hF : Differentiable ℝ F) (ε : ℝ)
    (c : RoundSpeedLoop E) :
    inducedLength F ε c=c.speed*∫ t in (0:ℝ)..2*π,
      unitSpeedFactor F (c.curve t) (normalize (deriv c.curve t))
        (fderiv ℝ F (c.curve t) (normalize (deriv c.curve t))) ε := by
  unfold inducedLength
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [Set.uIoc_of_le (by positivity)]
  filter_upwards [c.speed_ae] with t ht
  have hn : deriv c.curve t≠0 := by intro z;rw [z,norm_zero] at ht;exact c.pos.ne ht
  have d := (differentiableAt_of_deriv_ne_zero hn).hasDerivAt
  simpa only [ht] using physical_speed F ε c.curve t (deriv c.curve t) d c.unit hn (hF _)

#print axioms inducedLength_eq

#print axioms gauge_radial_differential
#print axioms physical_speed
end
end KiwiLean.S0002.Pullback
