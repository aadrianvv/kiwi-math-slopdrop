import KiwiLean.R406.SpectralCoeff

/-! The pentagon defect for the twisted transfer equation. Rotating
through a fifth turn multiplies the defect by a meromorphic coboundary.
The identities here are written without division. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData

def defect (C : ℂ → ℂ) (z : ℂ) := C (rot α*z) * C (rot (-α)*z) - 1 - C z

private lemma algebra (k l A B C D a b c d e : ℂ) (inv : k*l=1)
    (turn : l^2 = -(k^3))
    (h₁ : k*b+l*c = D*e) (h₂ : k*d+l*e = B*b)
    (h₃ : k*e+l*a = C*c) (h₄ : k*c+l*d = A*a) :
    (C*A-1-B)*c = -k*((B*D-1-A)*e) := by
  have P : (B*D-1-A)*e = k^2*d+l*B*c-A*e := by
    linear_combination -B * h₁ - k * h₂ + e * inv
  have Q : (C*A-1-B)*c = k*A*e+l^2*d-B*c := by
    linear_combination -A * h₃ - l * h₄ + c * inv
  rw [P,Q,turn]
  linear_combination B*c*inv

lemma third : rot (3*α) = rot (-(2*α)) := by
  rw [show 3*α = -(2*α)+2*π by unfold α;ring,rot_turn]

lemma neg_third : rot (-(3*α)) = rot (2*α) := by
  rw [rot_neg,third,←rot_neg,neg_neg]

variable {f C : ℂ → ℂ} (S : SpectralData α (π/5) f C)
include S

lemma defect_step (z : ℂ) :
    defect C (rot α*z) * f (rot (2*α)*z) =
    -rot (π/5) * (defect C z * f (rot (-α)*z)) := by
  have L := S.equation (rot (-α)*z)
  have R := S.equation (rot α*z)
  have T := S.equation (rot (2*α)*z)
  simp only [← mul_assoc,←rot_add,show 2*α + -α = α by ring,
    show -(2*α) + -α = -(3*α) by ring,neg_third] at L
  simp only [← mul_assoc,←rot_add,show 2*α + α = 3*α by ring,
    show -(2*α) + α = -α by ring,third] at R
  simp only [← mul_assoc,←rot_add,show 2*α + 2*α = -α + 2*π by unfold α;ring,
    rot_turn,neg_add_cancel,rot_zero,one_mul] at T
  have inv := inv_rot (π/5)
  have turn : rot (-(π/5)) ^2 = -(rot (π/5)^3) := by
    rw [sq,pow_succ,sq,←rot_add,←rot_add,←rot_add]
    rw [show π/5+π/5+π/5 = (-(π/5)+-(π/5))+π by ring,rot_add _ π,rot_pi]
    ring
  unfold defect
  rw [←mul_assoc (rot α),←mul_assoc (rot (-α)),rot_inv,one_mul,←rot_add,←two_mul]
  exact algebra _ _ _ _ _ _ _ _ _ _ _ inv turn L R T (S.equation z)

lemma defect_double (z : ℂ) :
    defect C (rot (2*α)*z) * (f (rot (2*α)*z)*f (rot (-(2*α))*z)) =
      rot α * defect C z * (f z * f (rot (-α)*z)) := by
  have H := S.defect_step (rot α*z)
  rw [←mul_assoc (rot α),←mul_assoc (rot (2*α)),←mul_assoc (rot (-α)),rot_inv,one_mul,
    ←rot_add,←two_mul,←rot_add (2*α),show 2*α+α=3*α by ring,third] at H
  have E : rot α = rot (π/5)*rot (π/5) := by rw [←rot_add];congr 1;unfold α;ring
  calc
    _ = defect C (rot (2*α)*z) * f (rot (-(2*α))*z) * f (rot (2*α)*z) := by ring
    _ = -rot (π/5) * f z * (defect C (rot α*z)*f (rot (2*α)*z)) := by rw [H];ring
    _ = _ := by rw [S.defect_step];nth_rw 1 [E];ring

end SpectralData
end KiwiLean.R406
