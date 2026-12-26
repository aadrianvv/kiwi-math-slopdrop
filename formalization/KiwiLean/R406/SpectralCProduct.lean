import KiwiLean.R406.SpectralNegative

/-! The genus-zero factorization of the reflection of the transfer
coefficient. Off the left half-plane its norm is strictly greater than
one and grows faster than a power in every strict right sector. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace SpectralData
variable {a δ : ℝ} {f C : ℂ → ℂ} (S : SpectralData a δ f C)
include S

lemma c_neg (z : ℂ) (h : C (-z) = 0) : ∃ t : ℝ, 0<t ∧ z=t := by
  obtain ⟨x,p,e⟩ := S.c_root _ h
  exact ⟨x,p,neg_injective e⟩

lemma c_prod : ∃ E, PositiveProduct (fun z => C (-z)) E := by
  have B : Set.Infinite {z | C (-z) = 0} := by
    apply (S.negative.2.1.image (neg_injective.injOn)).mono
    rintro _ ⟨z,h,rfl⟩
    exact show C (- -z) = 0 by rwa [neg_neg]
  have M : MinimalType (fun z => C (-z)) := by
    intro ε ep
    obtain ⟨A,p,H⟩ := S.minimal ε ep
    exact ⟨A,p,fun z => by simpa only [neg_zero,norm_neg] using H (-z)⟩
  obtain ⟨E,p,m,s,h⟩ := positive_genus_zero (g := fun z => C (-z))
    (S.diff.comp differentiable_id.neg) S.c_neg B M
  exact ⟨E,p,m,s,h⟩

lemma c_half {z : ℂ} (hz : 0 ≤ z.re) : 1 < ‖C z‖ := by
  obtain ⟨E,P⟩ := S.c_prod
  have B := P.lower_left (z := -z) (by rwa [Complex.neg_re,neg_nonpos])
  simp only [neg_neg,neg_zero,norm_div] at B
  exact S.c_big.trans_le ((one_le_div (zero_lt_one.trans S.c_big)).mp B)

lemma c_angle {b x : ℝ} (bp : 0 ≤ cos b) (xp : 0 ≤ x) : 1 < ‖C (rot b*↑x)‖ := by
  apply S.c_half
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,re_rot]
  exact mul_nonneg bp xp

lemma c_power (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x → B*x^n ≤ ‖C (rot a*↑x)‖ := by
  obtain ⟨E,P⟩ := S.c_prod
  have p := cos_pos_of_mem_Ioo (show a ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [S.ap,pi_pos],S.al⟩)
  obtain ⟨B,bp,H⟩ := P.left_power p n
  refine ⟨B,bp,fun x xp => ?_⟩
  simpa only [neg_neg] using H (-(rot a*↑x)) x xp
    (by simp [Complex.mul_re,re_rot])

end SpectralData
end KiwiLean.R406
