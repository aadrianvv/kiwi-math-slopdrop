import KiwiLean.R406.FactorCancel

/-! The nonreal phase case of the squared continuant. A quadratic identity separates the two conjugate values over a positive folded root. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Continuant
variable {H D : ℂ → ℂ} {u v κ : ℂ}

def quadratic (κ z : ℂ) := 1 - κ*z + z^2

theorem nonreal (dh : Differentiable ℂ H) (dD : Differentiable ℂ D)
    (nd : ∃ a, D a ≠ 0) (inv : u * v = 1)
    (sep : ∀ z, D z = 0 → H (u*z) ≠ H (v*z))
    (factor : ∀ z, D (u*z) * D (v*z) = quadratic κ (H z)^2) :
    ∃ J : ℂ → ℂ, Differentiable ℂ J ∧ ∀ z,
      J z * D z = (H (u*z) * H (v*z) - 1)^2 := by
  let f := fun z => quadratic κ (H (u*z)) * quadratic κ (H (v*z))
  let b := fun z => D (u^2*z) * D (v^2*z)
  have f1 (z : ℂ) : quadratic κ (H (u*z))^2 = D (u^2*z) * D z := by
    rw [←factor,←mul_assoc,←mul_assoc,mul_comm v,inv,one_mul,sq]
  have f2 (z : ℂ) : quadratic κ (H (v*z))^2 = D z * D (v^2*z) := by
    rw [←factor,←mul_assoc,inv,one_mul,←mul_assoc,sq]
  have sq : ∀ z, f z ^ 2 = b z * D z^2 := by
    intro z
    unfold f b
    rw [mul_pow,f1,f2];ring
  have cd := dD.continuous
  have ch := dh.continuous
  obtain ⟨k,dk,eq⟩ := Disk.square_divide (f := f)
    (by unfold f quadratic; fun_prop) dD nd (show Continuous b by unfold b; fun_prop) sq
  have ck := dk.continuous
  let L := fun z => H (v*z)^2 * D (u^2*z) + H (u*z)^2 * D (v^2*z) -
    2 * H (u*z) * H (v*z) * k z
  refine Disk.cancel_aux (f := fun z => (H (u*z) * H (v*z) - 1)^2) (by fun_prop)
    dD nd (b := fun z => (H (u*z) - H (v*z))^2) (by fun_prop)
    (k := L) (by unfold L; fun_prop) (fun z hz => pow_ne_zero 2 (sub_ne_zero.mpr (sep z hz))) ?_
  intro z
  have E := eq z
  unfold f at E
  have a : (H (u*z) * H (v*z) - 1) * (H (u*z) - H (v*z)) =
      H (v*z) * quadratic κ (H (u*z)) - H (u*z) * quadratic κ (H (v*z)) := by
    unfold quadratic; ring
  unfold L
  rw [←mul_pow,a]
  linear_combination H (v*z)^2 * f1 z + H (u*z)^2 * f2 z + 2 * H (u*z) * H (v*z) * E

end Continuant
end KiwiLean.R406
