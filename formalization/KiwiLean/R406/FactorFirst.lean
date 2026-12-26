import KiwiLean.R406.FactorSecond
import Mathlib.Tactic.LinearCombination

/-! The squared first continuant extends through zeros of the folded product. Its rotated product determines the next continuant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Continuant
variable {g D : ℂ → ℂ} {u v : ℂ}

theorem first (dg : Differentiable ℂ g) (dD : Differentiable ℂ D)
    (nd : ∃ a, D a ≠ 0) (inv : u * v = 1)
    (factor : ∀ z, D (u*z) * D (v*z) = (1 - g z)^2) :
    ∃ J : ℂ → ℂ, Differentiable ℂ J ∧ ∀ z,
      J z * D z = (g (u*z) * g (v*z) - 1)^2 := by
  let f := fun z => (1 - g (u*z)) * (1 - g (v*z))
  let b := fun z => D (u^2*z) * D (v^2*z)
  have f1 (z : ℂ) : (1 - g (u*z))^2 = D (u^2*z) * D z := by
    rw [←factor,←mul_assoc,←mul_assoc,mul_comm v,inv,one_mul,sq]
  have f2 (z : ℂ) : (1 - g (v*z))^2 = D z * D (v^2*z) := by
    rw [←factor,←mul_assoc,inv,one_mul,←mul_assoc,sq]
  have sq : ∀ z, f z ^ 2 = b z * D z^2 := by
    intro z
    unfold f b
    rw [mul_pow,f1,f2];ring
  have cb : Continuous b := by
    have := dD.continuous
    unfold b
    fun_prop
  obtain ⟨k,dk,eq⟩ := Disk.square_divide (f := f)
    (by unfold f; fun_prop) dD nd cb sq
  refine ⟨fun z => D (u^2*z) * g (v*z)^2 + 2 * g (v*z) * k z + D (v^2*z),
    by fun_prop,fun z => ?_⟩
  have E := eq z
  unfold f at E
  linear_combination 2 * g (v*z) * E - g (v*z)^2 * f1 z - f2 z

theorem iterate {J A : ℂ → ℂ} (dg : Differentiable ℂ g)
    (dJ : Differentiable ℂ J) (dA : Differentiable ℂ A)
    (ng : ∃ a, g a ≠ 1) (inv : u * v = 1)
    (factor : ∀ z, D (u*z) * D (v*z) = (1 - g z)^2)
    (j : ∀ z, J z * D z = (g (u*z) * g (v*z) - 1)^2)
    (a : ∀ z, (1-g z) * A z =
      g z * g (u^2*z) * g (v^2*z) - g (u^2*z) - g (v^2*z) + 1)
    (z : ℂ) : J (u*z) * J (v*z) = (1 + g z * A z)^2 := by
  obtain ⟨w,hw⟩ := ng
  have h := Disk.punctured (g := fun z => 1-g z) (by fun_prop)
    ⟨w, sub_ne_zero.mpr hw.symm⟩ z
  have cg := dg.continuous
  have cj := dJ.continuous
  have ca := dA.continuous
  have l : Continuous (fun t => J (u*t) * J (v*t)) := by fun_prop
  have r : Continuous (fun t => (1 + g t * A t)^2) := by fun_prop
  refine tendsto_nhds_unique_of_eventuallyEq
    ((l.tendsto z).mono_left (show 𝓝[≠] z ≤ 𝓝 z from nhdsWithin_le_nhds)) ((r.tendsto z).mono_left (show 𝓝[≠] z ≤ 𝓝 z from nhdsWithin_le_nhds)) ?_
  filter_upwards [h] with t ht
  have e : (g (u^2*t) * g t - 1) * (g t * g (v^2*t) - 1) =
      (1+g t*A t) * (1-g t) := by linear_combination -(g t) * a t
  apply mul_right_cancel₀ (pow_ne_zero 2 ht)
  rw [←mul_pow,←e, mul_pow,←factor t,mul_mul_mul_comm,j,j,
    show u * (u*t) = u^2*t by ring, show v * (u*t) = t by
      rw [←mul_assoc,mul_comm v,inv,one_mul],
    show v * (v*t) = v^2*t by ring,show u * (v*t) = t by rw [←mul_assoc,inv,one_mul]]

end Continuant
end KiwiLean.R406
