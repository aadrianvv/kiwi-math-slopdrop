import KiwiLean.R406.JoinFlat

/-! The dichotomy for an arbitrary pair of analytic limits. The flat
alternative leaves a positive trace at the fold on the positive axis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

def PowerShape (P : ℂ → ℂ) (a c : ℝ) : Prop :=
  ∀ z ∈ strip π, P z = c * Complex.exp (sectorOrder a * z)

lemma PowerShape.axis {P : ℂ → ℂ} {a c : ℝ} (H : PowerShape P a c) (x : ℝ) :
    (P x).re = c * exp (sectorOrder a * x) := by
  rw [H _ (real_mem x),←Complex.ofReal_mul,←Complex.ofReal_exp,
    ←Complex.ofReal_mul,Complex.ofReal_re]

lemma PowerShape.ray {P : ℂ → ℂ} {a c : ℝ} (H : PowerShape P a c)
    {t : ℝ} (ht : |t| < π) : (P (slide t 0)).re = c * profile a t := by
  have K : slide t 0 ∈ strip π := by simpa [strip,slide_im] using ht
  rw [H _ K,slide,zero_add,←mul_assoc (sectorOrder a:ℂ),←Complex.ofReal_mul,
    Complex.re_ofReal_mul,Complex.exp_re,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_im,Complex.ofReal_re,neg_zero,exp_zero,one_mul,profile]

namespace Join
variable {a d : ℝ} {P Q : ℂ → ℂ} (J : Join a d P Q)
include J

lemma powers {z : ℂ} (hz : z ∈ lower a) (neg : (P (slide π z)).re < 0) :
    PowerShape P a 1 ∧ PowerShape Q a (d / weight a) := by
  have h := J.vanishing hz neg
  have p := J.angle
  have PP := J.first.pure p h.1
  have PQ := J.second.pure p h.2
  have yp : P 0 = ((P 0).re:ℂ) := by simpa using J.first.axis_real 0
  have yq : Q 0 = ((Q 0).re:ℂ) := by simpa using J.second.axis_real 0
  have H : PowerShape Q a (Q 0).re := by
    intro w hw
    rw [PQ w hw,yq,Complex.ofReal_re]
  have e := J.central 0 (by simp [strip,p.gap_pos])
  have K := J.second.twin_re a 0
  rw [Complex.ofReal_zero] at K
  rw [K,J.norm,mul_one,H.ray (by rw [abs_of_pos p.pos];linarith [p.hi,pi_pos])] at e
  have E : (Q 0).re = d / weight a := by
    rw [eq_div_iff p.weight_pos.ne',show weight a = 2*profile a a from rfl,←e]
    ring
  refine ⟨fun w hw => ?_,by rwa [←E]⟩
  rw [PP w hw,yp,J.norm]

theorem dichotomy :
    ((∀ z ∈ strip π, (P z).re = 1) ∧ (twins Q (gap a) 0).re = d) ∨
    (PowerShape P a 1 ∧ PowerShape Q a (d / weight a)) := by
  by_cases h : ∀ z ∈ lower a, 0 ≤ (P (slide π z)).re
  · exact Or.inl ⟨J.flat h,J.flat_edge h⟩
  push Not at h
  obtain ⟨z,hz,nz⟩ := h
  exact Or.inr (J.powers hz nz)

end Join
end Scaling
end KiwiLean.R406
