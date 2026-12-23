import KiwiLean.S0002.RadialPullback
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-! Exact first and second ε derivatives of the genuine pullback speed.
For the explicit polynomial F the second coefficient below is a literal
polynomial in (u,z) on the unit tangent bundle, not an implicit spray term. -/
namespace KiwiLean.S0002.Pullback
noncomputable section
open Real MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem den_pos (d t : ℝ) : 0<denominator d t := by unfold denominator;positivity
private theorem den_zero (d : ℝ) : denominator d 0=1 := by simp [denominator]

private theorem den_contDiff (d : ℝ) (n : ℕ) : ContDiff ℝ n (denominator d) := by
  apply (show ContDiff ℝ n (fun t : ℝ ↦ 1+(t*d)^2) by fun_prop).sqrt
  intro t;positivity

private theorem den_deriv (d t : ℝ) : HasDerivAt (denominator d) ((t*d^2)/(denominator d t)) t := by
  have v := (((hasDerivAt_id t).mul_const d).fun_pow 2).const_add 1
  have hv : (fun t : ℝ ↦ 1+(t*d)^2) t≠0 := by positivity
  apply (v.sqrt hv).congr_deriv
  simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul,denominator]
  field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 1+(t*d)^2)]

private theorem den_second_zero (d : ℝ) : deriv (deriv (denominator d)) 0=d^2 := by
  have e : deriv (denominator d) = fun t ↦ t*d^2/denominator d t := funext (fun t ↦ (den_deriv d t).deriv)
  rw [e]
  have z := ((hasDerivAt_id (0:ℝ)).mul_const (d^2)).fun_div (den_deriv d 0) (den_pos d 0).ne'
  simpa [den_zero] using z.deriv

private theorem shift_zero (u z : E) (d : ℝ) : shiftedDirection u z d 0=z := by simp [shiftedDirection,den_zero]

private theorem shift_smooth (u z : E) (d : ℝ) (n : ℕ) : ContDiff ℝ n (shiftedDirection u z d) := by
  unfold shiftedDirection
  apply ((den_contDiff d n).inv (fun t ↦ (den_pos d t).ne')).smul
  fun_prop

private theorem shift_deriv_zero (u z : E) (d : ℝ) : HasDerivAt (shiftedDirection u z d) (d • u) 0 := by
  have a := (den_deriv d 0).inv (den_pos d 0).ne'
  have b := (hasDerivAt_const (0:ℝ) z).add (((hasDerivAt_id (0:ℝ)).mul_const d).smul_const u)
  apply (a.smul b).congr_deriv
  simp [den_zero]

private theorem scalar_jet (a r : ℝ→ℝ) (ca : ContDiff ℝ 2 a) (cr : ContDiff ℝ 2 r)
    (r0 : r 0=1) (r1 : deriv r 0=0) :
    let f (t : ℝ) := exp (t*a t)*r t
    deriv f 0=a 0 ∧ deriv (deriv f) 0=(a 0)^2+2*deriv a 0+deriv (deriv r) 0 := by
  let c (t : ℝ) := exp (t*a t)
  let b (t : ℝ) := a t+t*deriv a t
  have ad (t : ℝ) := ((ca.differentiable (by decide)) t).hasDerivAt
  have ad' (t : ℝ) := (ca.differentiable_deriv_two t).hasDerivAt
  have rd (t : ℝ) := ((cr.differentiable (by decide)) t).hasDerivAt
  have rd' (t : ℝ) := (cr.differentiable_deriv_two t).hasDerivAt
  have cd (t : ℝ) : HasDerivAt c (c t*b t) t := by
    simpa [c,b] using ((hasDerivAt_id t).mul (ad t)).exp
  have bd : HasDerivAt b (2*deriv a 0) 0 := by
    apply ((ad 0).add ((hasDerivAt_id (0:ℝ)).mul (ad' 0))).congr_deriv
    simp only [id_eq,one_mul,zero_mul,add_zero];ring
  have fd (t : ℝ) : deriv (fun s ↦ c s*r s) t=(c t*b t)*r t+c t*deriv r t := (cd t).mul (rd t) |>.deriv
  have fdd := ((((cd 0).mul bd).mul (rd 0)).add ((cd 0).mul (rd' 0))).deriv
  change deriv (fun t ↦ c t*r t) 0=_ ∧ deriv (deriv (fun t ↦ c t*r t)) 0=_
  constructor
  · rw [fd];simp [c,b,r0,r1]
  · rw [funext fd]
    convert fdd using 1
    dsimp [c,b];rw [r0,r1];norm_num;ring

/-- Twice the actual coefficient of ε². On tangential orthonormal pairs z,u
and d=DF(u)[z] this involves only polynomial evaluations and derivatives. -/
def twiceSecond (F : E→ℝ) (u z : E) (d : ℝ) :=
  (F u-F z)^2+d^2-2*d*(fderiv ℝ F z u)

theorem unit_speed_jet (F : E→ℝ) (hF : ContDiff ℝ 2 F) (u z : E) (d : ℝ) :
    unitSpeedFactor F u z d 0=1 ∧ deriv (unitSpeedFactor F u z d) 0=F u-F z ∧
      iteratedDeriv 2 (unitSpeedFactor F u z d) 0=twiceSecond F u z d := by
  let a (t : ℝ) := F u-F (shiftedDirection u z d t)
  have ac : ContDiff ℝ 2 a := contDiff_const.sub (hF.comp (shift_smooth u z d 2))
  have a0 : a 0=F u-F z := by dsimp [a];rw [shift_zero]
  have da : deriv a 0= -d*(fderiv ℝ F z u) := by
    have H := ((hF.differentiable (by decide) z).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (shift_deriv_zero u z d) (shift_zero u z d).symm).const_sub (F u)
    change deriv (fun x ↦ F u-F (shiftedDirection u z d x)) 0=_
    have D : deriv (fun x ↦ F u-F (shiftedDirection u z d x)) 0= -(fderiv ℝ F z (d • u)) := H.deriv
    rw [D,map_smul];simp only [smul_eq_mul,neg_mul]
  have vd : deriv (denominator d) 0=0 := by simpa [den_zero] using (den_deriv d 0).deriv
  have H := scalar_jet a (denominator d) ac (den_contDiff d 2) (den_zero d) vd
  refine ⟨by simp [unitSpeedFactor,den_zero],H.1.trans a0,?_⟩
  rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  change deriv (deriv (fun x ↦ exp (x*a x)*denominator d x)) 0=_
  rw [H.2,a0,da,den_second_zero,twiceSecond];ring

#print axioms unit_speed_jet
end
end KiwiLean.S0002.Pullback
