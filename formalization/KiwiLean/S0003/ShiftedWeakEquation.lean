import KiwiLean.S0003.PolarizationFromParallelogram
import KiwiLean.S0003.GroundFromQuadraticMinimum
/-! Genuine L² Euler equation of a shifted quadratic energy. Tests lie in
the actual finite-energy subspace, which need not be dense in all L². -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : Submodule ℝ H}

structure NonnegativeQuadraticEnergy (K : Submodule ℝ H) where
  E : K → ℝ
  nn : ∀u,0≤E u
  hom : ∀(c:ℝ)(u:K),E (c • u)=c^2*E u
  par : ∀u v,E (u+v)+E (u-v)=2*E u+2*E v

namespace NonnegativeQuadraticEnergy
variable (Q : NonnegativeQuadraticEnergy K)

def Weak (f:H) (u:K) : Prop :=
  ∀v:K,⟪(u:H),(v:H)⟫+energyPolar Q.E u v=⟪f,(v:H)⟫

theorem polar_self (u:K) : energyPolar Q.E u u=Q.E u := by
  have zero : Q.E 0=0 := by simpa using Q.hom 0 u
  unfold energyPolar
  rw [←two_smul ℝ u, Q.hom, sub_self, zero]
  ring

theorem weak_of_minimum (f:H) (u:K)
    (least:∀v:K,Q.E u+‖(u:H)-f‖^2≤Q.E v+‖(v:H)-f‖^2) : Q.Weak f u := by
  intro v
  let b := 2*(⟪(u:H),(v:H)⟫+energyPolar Q.E u v-⟪f,(v:H)⟫)
  have hc : Q.E (u+v)-Q.E u-Q.E v=2*energyPolar Q.E u v := by
    unfold energyPolar
    linarith [Q.par u v]
  have quad (t:ℝ) : 0≤(Q.E v+‖(v:H)‖^2)*t^2+b*t := by
    have h := least (u+t • v)
    change Q.E u+‖(u:H)-f‖^2 ≤ Q.E (u+t • v)+‖((u:H)+t • (v:H))-f‖^2 at h
    rw [energy_quadratic_expansion Q.E Q.hom Q.par Q.nn u v t,hc,
      show (u:H)+t • (v:H)-f=((u:H)-f)+t • (v:H) by abel,norm_add_sq_real,
      real_inner_smul_right,inner_sub_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
    dsimp only [b]
    nlinarith only [h]
  have lin := linear_term_zero_of_nonnegative_quadratic _ _ (add_nonneg (Q.nn v) (sq_nonneg _)) quad
  dsimp only [b] at lin
  linarith

theorem weak_zero : Q.Weak 0 0 := by
  intro v
  simp only [Submodule.coe_zero,inner_zero_left,polar_zero_left Q.E Q.hom,add_zero]

theorem weak_add {f g:H} {u w:K} (hu:Q.Weak f u) (hw:Q.Weak g w) :
    Q.Weak (f+g) (u+w) := by
  intro v
  simp only [Submodule.coe_add,inner_add_left,polar_add_left Q.E Q.hom Q.par]
  linarith [hu v,hw v]

theorem weak_smul (t:ℝ) {f:H} {u:K} (hu:Q.Weak f u) : Q.Weak (t • f) (t • u) := by
  intro v
  simp only [Submodule.coe_smul_of_tower,real_inner_smul_left,
    polar_real_smul_left Q.E Q.hom Q.par Q.nn]
  rw [←mul_add,hu v]

theorem weak_unique {f:H} {u w:K} (hu:Q.Weak f u) (hw:Q.Weak f w) : u=w := by
  have m := Q.weak_add hu (Q.weak_smul (-1) hw)
  have n : Q.Weak 0 (u-w) := by simpa only [neg_one_smul,add_neg_cancel,sub_eq_add_neg] using m
  have h := n (u-w)
  rw [Q.polar_self,inner_zero_left,real_inner_self_eq_norm_sq] at h
  have z : ‖((u-w:K):H)‖=0 := by nlinarith [Q.nn (u-w),norm_nonneg ((u-w:K):H)]
  exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp z))

theorem weak_norm (f:H) (u:K) (h:Q.Weak f u) : ‖(u:H)‖≤‖f‖ := by
  have p := h u
  rw [Q.polar_self,real_inner_self_eq_norm_sq] at p
  have cs := real_inner_le_norm f (u:H)
  by_contra! contra
  nlinarith [Q.nn u,mul_pos (sub_pos.mpr contra) (lt_of_le_of_lt (norm_nonneg f) contra)]

theorem weak_energy (f:H) (u:K) (h:Q.Weak f u) : Q.E u≤‖f‖^2 := by
  have p := h u
  rw [Q.polar_self,real_inner_self_eq_norm_sq] at p
  have cs := (real_inner_le_norm f (u:H)).trans (mul_le_mul_of_nonneg_left (Q.weak_norm f u h) (norm_nonneg f))
  nlinarith only [p,cs,sq_nonneg ‖(u:H)‖]

end NonnegativeQuadraticEnergy
#print axioms NonnegativeQuadraticEnergy.weak_of_minimum
#print axioms NonnegativeQuadraticEnergy.weak_unique
#print axioms NonnegativeQuadraticEnergy.weak_norm
#print axioms NonnegativeQuadraticEnergy.weak_energy
end KiwiLean.S0003
