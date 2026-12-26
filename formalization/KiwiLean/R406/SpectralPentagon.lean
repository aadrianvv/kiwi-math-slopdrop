import KiwiLean.R406.SpectralEstimate
import KiwiLean.R406.SpectralVanish
import KiwiLean.R406.SpectralCProduct

/-! The exceptional solution from the twisted transfer identity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData
variable {f C : ℂ → ℂ} (S : SpectralData α (π/5) f C)
include S

theorem special_equation
    (lower : ∃ c : ℝ, 0<c ∧ ∀ x : ℝ, 0≤x → c ≤ Real.exp (2*x) *
      (‖f (rot (π/5) * ↑(Real.exp x))‖ * ‖f (rot (3*π/5) * ↑(Real.exp x))‖)) :
    Pentagon (fun z => -C (-z)) := by
  obtain ⟨U,du,e,r,s⟩ := S.entire_defect
  have H := multiplier_zero du r s (S.defect_tilted e lower)
  intro z
  have K := e (-z)
  rw [H,zero_mul,defect,rot_neg,rot_α,mul_neg,mul_neg] at K
  rw [neg_mul_neg]
  linear_combination K

theorem special
    (lower : ∃ c : ℝ, 0<c ∧ ∀ x : ℝ, 0≤x → c ≤ Real.exp (2*x) *
      (‖f (rot (π/5) * ↑(Real.exp x))‖ * ‖f (rot (3*π/5) * ↑(Real.exp x))‖)) :
    ThreeRays α (fun z => -C (-z)) := by
  have E := S.special_equation lower
  constructor
  · exact (S.diff.comp differentiable_id.neg).neg
  · intro z hz
    obtain ⟨x,p,e⟩ := S.c_neg z (neg_eq_zero.mp hz)
    exact ⟨x,p.le,e⟩
  · apply (S.negative.2.1.image neg_injective.injOn).mono
    rintro _ ⟨z,hz,rfl⟩
    exact show -C (- -z) = 0 by rwa [neg_neg,neg_eq_zero]
  · intro z hz
    rcases (E.one_iff z).mp hz with q|q
    · obtain ⟨x,p,e⟩ := S.c_neg _ (neg_eq_zero.mp q)
      refine ⟨x,p.le,Or.inr ?_⟩
      rw [rot_neg,rot_α,←e,←mul_assoc,conj_mul_ω,one_mul]
    obtain ⟨x,p,e⟩ := S.c_neg _ (neg_eq_zero.mp q)
    refine ⟨x,p.le,Or.inl ?_⟩
    rw [rot_α,←e,←mul_assoc,ω_mul_conj,one_mul]
  · have inj : Function.Injective (fun z : ℂ => -ω*z) :=
      fun _ _ e => mul_left_cancel₀ (neg_ne_zero.mpr (rot_nonzero α)) e
    apply (S.negative.2.1.image inj.injOn).mono
    rintro _ ⟨z,hz,rfl⟩
    apply (E.one_iff _).mpr
    right
    change C z = 0 at hz
    change -C (-(conj ω * (-ω*z))) = 0
    rw [neg_mul,mul_neg,←mul_assoc,conj_mul_ω,one_mul,neg_neg,hz,neg_zero]

#print axioms special
end SpectralData
end KiwiLean.R406
