import KiwiLean.R406.ThreeRays
import KiwiLean.R406.FactorQuotient

/-! Spectral data in the normalization of Eremenko's equation (16).
The phase twist is kept throughout the negative-zero argument. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

structure SpectralData (a δ : ℝ) (f C : ℂ → ℂ) : Prop where
  ap : 0 < a
  al : a < π/2
  dp : 0 ≤ δ
  dl : δ ≤ π/5
  entire : Differentiable ℂ f
  origin : f 0 = 1
  positive : ∀ z, f z = 0 → ∃ t : ℝ, 0 < t ∧ z=t
  many : Set.Infinite {z | f z=0}
  growth : MinimalType f
  diff : Differentiable ℂ C
  omitRay : ∀ x : ℝ, 0 ≤ x → C x ≠ 0
  initial : C 0 = ↑(2*cos δ : ℝ)
  equation : ∀ z, rot δ * f (rot (2*a)*z) + rot (-δ) * f (rot (-(2*a))*z) = C z * f z

namespace SpectralData

variable {a δ : ℝ} {f C : ℂ → ℂ} (S : SpectralData a δ f C)
include S

lemma c_big : 1 < ‖C 0‖ := by
  have K := cos_lt_cos_of_nonneg_of_le_pi S.dp (by linarith [pi_pos] : π/3 ≤ π)
    (by linarith [S.dl,pi_pos] : δ < π/3)
  rw [cos_pi_div_three] at K
  rw [S.initial,Complex.norm_real,norm_eq_abs]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

lemma minimal : MinimalType C := by
  intro ε ep
  obtain ⟨B,bp,H⟩ := S.growth (ε/24) (by positivity)
  rw [S.origin,norm_one] at H
  simp only [one_mul] at H
  refine ⟨6*(B+1)+ε,by positivity,fun z => ?_⟩
  let R := 4*(1+‖z‖)
  let M := B+1 + ε/24 * R
  have rp : 0 < R := by unfold R;positivity
  have mp : 0 < M := by unfold M;positivity
  have lo : exp (-M) ≤ ‖f 0‖ := by
    rw [S.origin,norm_one,exp_le_one_iff]
    linarith
  have K (x : ℂ) (hx : ‖x‖ = R) : ‖f x‖ ≤ exp M := by
    apply (H x).trans
    rw [hx,exp_le_exp]
    unfold M;linarith
  have D (x : ℂ) (hx : ‖x‖ = R) : ‖C x * f x‖ ≤ exp M := by
    rw [←S.equation]
    apply (norm_add_le ..).trans
    simp only [norm_mul,norm_rot,one_mul]
    have U := H (rot (2*a)*x)
    have V := H (rot (-(2*a))*x)
    simp only [norm_mul,norm_rot,one_mul,hx] at U V
    rw [show M = 1 + (B+ε/24*R) by unfold M;ring,exp_add]
    linarith [mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (B+ε/24*R)).le]
  have Q := Disk.quotient S.diff S.entire rp mp lo K D
    (show ‖z‖ ≤ R/4 by unfold R;linarith)
  apply Q.trans
  apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le S.c_big.le)
  exact exp_le_exp.mpr (by unfold M R;linarith)

end SpectralData
end KiwiLean.R406
