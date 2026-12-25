import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic
/-! # A planar affine support coordinate for an exterior collar escape
Near a unit boundary point a small chord ball is used for docking. For the
opposite connector we instead use a half-plane: the exterior of a ball need
not be convex. This trades the fixed macroscopic distance b for b²/2, but
does *not* change the linear width of the small source packets. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Complex Metric Real
def faceLevel (u z:ℂ):ℝ:=1+(u*z).re
theorem faceLevel_lip {u:ℂ} (unit:‖u‖=1) (z w:ℂ):
    faceLevel u z-faceLevel u w≤dist z w:=by
  calc
    _=(u*(z-w)).re:=by simp [faceLevel,mul_sub]
    _≤‖u*(z-w)‖:=Complex.re_le_norm _
    _=dist z w:=by rw [norm_mul,unit,one_mul,dist_eq_norm]
theorem faceLevel_affine (u x y:ℂ) (p q:ℝ) (s:p+q=1):
    faceLevel u (p•x+q•y)=p*faceLevel u x+q*faceLevel u y:=by
  simp only [faceLevel,mul_add,mul_smul_comm,Complex.add_re,Complex.smul_re,smul_eq_mul]
  linarith only [s]
theorem faceLevel_convex (u:ℂ) (h:ℝ):Convex ℝ {z|h≤faceLevel u z}:=by
  intro x hx y hy a b ap bp sum
  change h≤faceLevel u (a•x+b•y)
  rw [faceLevel_affine _ _ _ _ _ sum]
  calc
    h=(a+b)*h:=by rw [sum,one_mul]
    _≤_:=by rw [add_mul];exact add_le_add (mul_le_mul_of_nonneg_left hx ap) (mul_le_mul_of_nonneg_left hy bp)
theorem negOne_chord_sq {z:ℂ} (norm:‖z‖≤1):dist z (-1)^2≤2*(1+z.re):=by
  have n2:Complex.normSq z≤1:=by rw [←Complex.sq_norm];nlinarith only [norm,norm_nonneg z]
  simp only [dist_eq_norm,sub_neg_eq_add,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,add_zero] at n2 ⊢
  nlinarith only [n2]
theorem support_le_negOne_chord (z:ℂ):1+z.re≤dist z (-1):=by
  have e:=Complex.re_le_norm (z+1)
  simpa only [dist_eq_norm,sub_neg_eq_add,Complex.add_re,Complex.one_re,add_comm z.re] using e
#print axioms faceLevel_affine
#print axioms faceLevel_convex
#print axioms negOne_chord_sq
end KiwiLean.R404.RingTransfer

