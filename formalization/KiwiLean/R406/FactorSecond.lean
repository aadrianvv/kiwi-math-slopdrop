import KiwiLean.R406.FactorSquare

/-! The second continuant extends through common roots without choosing any half powers. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Continuant
variable {g D : ℂ → ℂ} {u v : ℂ}

theorem second (dg : Differentiable ℂ g) (dD : Differentiable ℂ D)
    (ng : ∃ a, g a ≠ 1) (inv : u * v = 1)
    (factor : ∀ z, D (u*z) * D (v*z) = (1 - g z)^2) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ ∀ z,
      (1-g z) * A z = g z * g (u^2*z) * g (v^2*z) - g (u^2*z) - g (v^2*z) + 1 := by
  let f := fun z => (1 - g (u^2*z)) * (1 - g (v^2*z))
  let b := fun z => D (u^3*z) * D (v^3*z)
  have sq : ∀ z, f z ^ 2 = b z * (1-g z)^2 := by
    intro z
    have e := factor (u^2*z)
    have h := factor (v^2*z)
    rw [show v * (u^2*z) = u*z by linear_combination u*z * inv,
      show u * (u^2*z) = u^3*z by ring] at e
    rw [show u * (v^2*z) = v*z by linear_combination v*z * inv,
      show v * (v^2*z) = v^3*z by ring] at h
    unfold f b
    rw [mul_pow,←e,←h,←factor z]
    ring
  obtain ⟨a,ha⟩ := ng
  have cb : Continuous b := by
    have := dD.continuous
    unfold b
    fun_prop
  obtain ⟨k,dk,eq⟩ := Disk.square_divide (f := f) (g := fun z => 1-g z)
    (by unfold f; fun_prop) (by fun_prop) ⟨a,sub_ne_zero.mpr ha.symm⟩ cb sq
  refine ⟨fun z => k z - g (u^2*z) * g (v^2*z),by fun_prop,fun z => ?_⟩
  have E := eq z
  unfold f at E
  linear_combination E

end Continuant
end KiwiLean.R406
