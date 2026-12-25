import KiwiLean.R404.RingRoughSupportCoord
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-! An affine support coordinate chosen *after* observing the exit point
preserves the whole chord length, not only its square. Its maximum over the
closed disk occurs at an explicit unit point, possibly different for each exit. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Complex Metric Real
theorem exact_chord_support (z ξ:ℂ):
    ∃u:ℂ,‖u‖=1 ∧ faceLevel u z-faceLevel u ξ=dist z ξ:=by
 let w:=z-ξ
 let d:=Complex.exp ((Complex.arg w:ℂ)*Complex.I)
 have un:‖d‖=1:=by simp [d,Complex.norm_exp]
 have nz:d≠0:=by simpa only [d] using Complex.exp_ne_zero ((Complex.arg w:ℂ)*Complex.I)
 have polar:(‖w‖:ℂ)*d=w:=Complex.norm_mul_exp_arg_mul_I w
 have e:d⁻¹*w=(‖w‖:ℂ):=by
   calc
    _=d⁻¹*((‖w‖:ℂ)*d):=congrArg (d⁻¹*·) polar.symm
    _=_:=by rw [mul_comm (‖w‖:ℂ) d,inv_mul_cancel_left₀ nz]
 refine ⟨d⁻¹,by rw [norm_inv,un,inv_one],?_⟩
 calc
  _=(d⁻¹*(z-ξ)).re:=by simp [faceLevel,mul_sub]
  _=‖w‖:=congrArg Complex.re e
  _=dist z ξ:=(dist_eq_norm z ξ).symm
theorem current_support_le_unit_tip {u z:ℂ}(un:‖u‖=1)(inDisk:‖z‖≤1):
    faceLevel u z≤faceLevel u u⁻¹:=by
 have nz:u≠0:=by intro h;simp [h] at un
 have h: (u*z).re≤1:= (Complex.re_le_norm _).trans (by simpa only [norm_mul,un,one_mul] using inDisk)
 simpa only [faceLevel,mul_inv_cancel₀ nz,Complex.one_re,add_le_add_iff_left] using h
#print axioms exact_chord_support
#print axioms current_support_le_unit_tip
end KiwiLean.R404.RingTransfer
