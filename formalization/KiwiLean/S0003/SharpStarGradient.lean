import KiwiLean.S0003.StarTangent
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! The radial and angular derivatives of a star-shaped Newtonian trial
must be orthogonal. Bounding their norms separately and squaring their
sum would introduce a spurious linear error, at the exact order of the
cover-time shift. This estimate proves the quadratic angular charge. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real
open scoped RealInnerProductSpace
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem star_angular_charge {e:H} (unit:‖e‖=1) (v:H) (L:H→L[ℝ]ℝ) {R g:ℝ}
    (rn:0≤R) (bound:‖L‖≤g):
    (L (starTangent e v)-R*⟪e,v⟫)^2≤(g^2+R^2)*‖v‖^2:=by
  let t:=⟪e,v⟫
  let P:=starTangent e v
  have gn:0≤g:=L.opNorm_nonneg.trans bound
  have lp:|L P|≤g*‖P‖:=(L.le_opNorm _).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  have a:|L P-R*t|≤g*‖P‖+R*|t|:=by
    calc
      _ ≤ |L P|+|R*t| := norm_sub_le (L P) (R*t)
      _ ≤ _ :=by rw [abs_mul,abs_of_nonneg rn];exact add_le_add lp le_rfl
  have cs:(g*‖P‖+R*|t|)^2≤(g^2+R^2)*(‖P‖^2+|t|^2):=by
    nlinarith only [sq_nonneg (g*|t|-R*‖P‖)]
  have out:=((sq_le_sq₀ (abs_nonneg _) (add_nonneg (mul_nonneg gn (norm_nonneg _)) (mul_nonneg rn (abs_nonneg _)))).mpr a).trans cs
  rw [sq_abs,sq_abs] at out
  have sz:‖P‖^2+t^2=‖v‖^2:=star_pythagoras unit v
  rw [sz] at out
  exact out

theorem star_gradient_norm_sq {e:H} (unit:‖e‖=1) (D L:H→L[ℝ]ℝ) {a R g:ℝ}
    (an:0≤a) (rn:0≤R) (bound:‖L‖≤g)
    (read:∀v,D v=a*(L (starTangent e v)-R*⟪e,v⟫)):
    ‖D‖^2≤a^2*(g^2+R^2):=by
  let S:=g^2+R^2
  have sn:0≤S:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have bd:‖D‖≤a*sqrt S:=by
    apply D.opNorm_le_bound (mul_nonneg an (sqrt_nonneg _))
    intro v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg an (sqrt_nonneg _)) (norm_nonneg _))).mp
    rw [Real.norm_eq_abs,sq_abs,read,mul_pow,mul_pow,mul_pow,Real.sq_sqrt sn]
    calc
      _ ≤ a^2*(S*‖v‖^2) := mul_le_mul_of_nonneg_left (star_angular_charge unit v L rn bound) (sq_nonneg _)
      _ = _ := by ring
  have z:‖D‖^2≤(a*sqrt S)^2 := (sq_le_sq₀ D.opNorm_nonneg (mul_nonneg an (sqrt_nonneg _))).mpr bd
  rwa [mul_pow,Real.sq_sqrt sn] at z

#print axioms star_angular_charge
#print axioms star_gradient_norm_sq
end KiwiLean.S0003

