import KiwiLean.R007.RepeatedPole
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Explicit Cameron–Martin forcing of a strict interior displacement
in the real repeated-pole filter, flat in the full state at both ends.
The forcing is continuous, hence square-integrable on every compact
window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real MeasureTheory Set

def hump (T x:ℝ):ℝ:=x^2*(T-x)^2
def humpD (T x:ℝ):ℝ:=2*x*(T-x)^2-2*x^2*(T-x)
def humpDD (T x:ℝ):ℝ:=2*(T-x)^2-8*x*(T-x)+2*x^2
def dipDrive (T x:ℝ):ℝ:=-sqrt 2*exp (-x/2)*humpDD T x
def dipReadout (T x:ℝ):ℝ:=-exp (-x/2)*hump T x

private theorem linDer (T x:ℝ):HasDerivAt (fun y:ℝ=>T-y) (-1) x := by
  exact (hasDerivAt_id' x).const_sub T

theorem hump_der (T x:ℝ) : HasDerivAt (hump T) (humpD T x) x := by
  convert (((hasDerivAt_id' x).pow 2).mul ((linDer T x).pow 2)) using 1 <;> first | rfl | (dsimp [humpD]; ring)

theorem humpD_der (T x:ℝ) : HasDerivAt (humpD T) (humpDD T x) x := by
  have H:=((((hasDerivAt_id' x).const_mul 2).mul ((linDer T x).pow 2)).sub
    ((((hasDerivAt_id' x).pow 2).const_mul 2).mul (linDer T x)))
  convert H using 1 <;> first | rfl | (dsimp [humpD,humpDD]; ring)

theorem dipDrive_cont (T:ℝ):Continuous (dipDrive T) := by unfold dipDrive humpDD;fun_prop

private theorem primitive (T x:ℝ): (∫ y in 0..x,humpDD T y)=humpD T x := by
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=x) (fun u _=>humpD_der T u)
    ((by unfold humpDD; fun_prop : Continuous (humpDD T)).intervalIntegrable _ _)
  simpa [humpD] using H

private theorem weighted_primitive (T x:ℝ): (∫y in 0..x,(x-y)*humpDD T y)=hump T x := by
  let f:=fun y=>(x-y)*humpD T y+hump T y
  have der (y:ℝ) : HasDerivAt f ((x-y)*humpDD T y) y := by
    convert (((linDer x y).mul (humpD_der T y)).add (hump_der T y)) using 1
    ring
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x) (fun u _=>der u)
    ((by unfold humpDD;fun_prop : Continuous (fun y=>(x-y)*humpDD T y)).intervalIntegrable _ _)
  simpa [f,hump,humpD] using H

private theorem force_cancel (T x y:ℝ):velocity (x-y)*dipDrive T y =
      (-exp (-x/2))*humpDD T y := by
  have E:exp (-(x-y)/2)*exp (-y/2)=exp (-x/2):=by rw [←exp_add];congr 1;ring
  calc
    _ = -(exp (-(x-y)/2)*exp (-y/2))*humpDD T y := by
      unfold velocity dipDrive
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
    _ = _ := by rw [E]

theorem velocity_drive (T x:ℝ) :
    (∫y in 0..x,velocity (x-y)*dipDrive T y)=-exp (-x/2)*humpD T x := by
  simp_rw [force_cancel]
  rw [intervalIntegral.integral_const_mul,primitive]

theorem position_drive (T x:ℝ) :
    (∫y in 0..x,position (x-y)*dipDrive T y)=dipReadout T x := by
  have E(y:ℝ):position (x-y)*dipDrive T y=(-exp (-x/2))*((x-y)*humpDD T y):=by
    rw [position,mul_assoc,force_cancel]
    ring
  simp_rw [E]
  rw [intervalIntegral.integral_const_mul,weighted_primitive]
  rfl

theorem dipReadout_nonpos (T x:ℝ):dipReadout T x≤0:=by
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
theorem dipReadout_neg {T x:ℝ} (h:x∈Ioo 0 T):dipReadout T x<0:=by
  unfold dipReadout hump
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (exp_pos _))
    (mul_pos (sq_pos_of_pos h.1) (sq_pos_of_pos (sub_pos.mpr h.2)))

#print axioms velocity_drive
#print axioms position_drive
#print axioms dipReadout_neg
end KiwiLean.R007.Gaussian
