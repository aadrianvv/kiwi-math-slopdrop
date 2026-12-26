import KiwiLean.R406.SpectralDInfinite

/-! Eremenko's three-ray solution obtained from the two transfer
coefficients. The zero and one sets are both infinite. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData
variable {a δ : ℝ} {f C : ℂ → ℂ} (S : SpectralData a δ f C)
include S

lemma c_turn {b : ℝ} {z : ℂ} (h : C (-rot (-b)*z) = 0) :
    ∃ t : ℝ, 0 ≤ t ∧ z = rot b * ↑t := by
  obtain ⟨x,p,e⟩ := S.c_root _ h
  rw [neg_mul,neg_inj] at e
  exact ⟨x,p.le,by rw [←e,←mul_assoc,inv_rot,one_mul]⟩

theorem rays (h : a ≤ π/3) :
    ThreeRays a (fun z => 1 - C (-rot (-a)*z) * C (-rot a*z)) := by
  have E (z : ℂ) : 1 - C (-rot (-a)*z) * C (-rot a*z) = - D a C (-z) := by
    simp [D,neg_mul]
  constructor
  · exact Differentiable.const_sub
      ((S.diff.comp (differentiable_id.const_mul _)).mul
        (S.diff.comp (differentiable_id.const_mul _))) _
  · intro z hz
    rw [E,neg_eq_zero] at hz
    obtain ⟨x,p,e⟩ := S.d_root h _ hz
    exact ⟨x,p.le,neg_injective e⟩
  · apply (S.d_many.image neg_injective.injOn).mono
    rintro _ ⟨z,hz,rfl⟩
    change 1 - C _ * C _ = 0
    rw [E,neg_neg,neg_eq_zero]
    exact hz
  · intro z hz
    rcases mul_eq_zero.mp (sub_eq_self.mp hz) with q|q
    · obtain ⟨x,p,e⟩ := S.c_turn q
      exact ⟨x,p,Or.inl e⟩
    obtain ⟨x,p,e⟩ := S.c_turn (b := -a) (z := z) (by rwa [neg_neg])
    exact ⟨x,p,Or.inr e⟩
  · have inj : Function.Injective (fun z : ℂ => -rot a*z) :=
      fun _ _ e => mul_left_cancel₀ (neg_ne_zero.mpr (rot_nonzero _)) e
    apply (S.negative.2.1.image inj.injOn).mono
    rintro _ ⟨z,hz,rfl⟩
    change C z = 0 at hz
    have B : -rot (-a) * (-rot a*z) = z := by rw [←mul_assoc,neg_mul_neg,rot_inv,one_mul]
    change 1 - C _ * C _ = 1
    rw [B,hz,zero_mul,sub_zero]

#print axioms rays
end SpectralData
end KiwiLean.R406
