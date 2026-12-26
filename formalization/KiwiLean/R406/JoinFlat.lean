import KiwiLean.R406.JoinPositive
import KiwiLean.R406.Gluing

/-! Exponentiation eliminates the additive jump. The bounded holomorphic
function on the resulting cylinder is constant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

lemma kill_jump (c : ℝ) :
    ∃ r : ℝ, 0 < r ∧ Complex.exp (-(r:ℂ)*(c * Complex.I)) = 1 := by
  rcases lt_trichotomy c 0 with h|h|h
  · refine ⟨-(2*π)/c,div_pos_of_neg_of_neg (by have := pi_pos;linarith) h,?_⟩
    rw [←mul_assoc,neg_mul,←Complex.ofReal_mul,div_mul_cancel₀ _ h.ne,
      Complex.ofReal_neg,neg_neg,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]
  · exact ⟨1,one_pos,by simp [h]⟩
  refine ⟨2*π/c,by positivity,?_⟩
  rw [←mul_assoc,neg_mul,←Complex.ofReal_mul,div_mul_cancel₀ _ h.ne',neg_mul,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]

namespace Join
variable {a d : ℝ} {P Q : ℂ → ℂ} (J : Join a d P Q)
  (nn : ∀ z ∈ lower a, 0 ≤ (P (slide π z)).re)
include J nn

lemma flat : ∀ z ∈ strip π, (P z).re = 1 := by
  obtain ⟨c,hc⟩ := J.jump nn
  obtain ⟨r,rp,hr⟩ := kill_jump c
  let A := fun z => Complex.exp (-(r:ℂ)*(d * P z))
  let B := fun z => Complex.exp (-(r:ℂ)*(twins Q (gap a) z))
  have U (z : ℂ) (hz : z ∈ lower a) : A (slide π z) = B z := by
    unfold B A
    rw [hc z hz,mul_add,Complex.exp_add,hr,mul_one]
  have C : Gluing a A B := by
    refine ⟨J.angle,?_,?_,U,?_,?_⟩
    · exact (differentiableOn_const _ |>.mul
        (differentiableOn_const _ |>.mul J.first.diff)).cexp
    · exact (differentiableOn_const _ |>.mul J.exterior_diff).cexp
    · intro z hz hp
      have K : conj z ∈ lower a := by
        refine ⟨?_,?_⟩
        · simpa [strip] using hz
        change (conj z).im < 0
        rwa [Complex.conj_im,neg_lt_zero]
      have E := congrArg (fun w : ℂ => conj w) (U _ K)
      simp only [A,B,←Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal,←J.first.symm,
        ←J.second.twin_symm,slide_conj,starRingEnd_self_apply] at E
      exact E
    intro z hz
    unfold A
    rw [Complex.norm_exp,exp_le_one_iff,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,neg_nonpos]
    exact mul_nonneg rp.le (mul_nonneg J.degree.le (J.nonneg_all nn z hz))
  intro z hz
  have E := congrArg (fun z : ℂ => ‖z‖) (C.rigid z hz)
  simp only [A,Complex.norm_exp,exp_eq_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,J.norm,
    neg_inj] at E
  exact mul_left_cancel₀ J.degree.ne' (mul_left_cancel₀ rp.ne' E)

lemma flat_edge : (twins Q (gap a) 0).re = d := by
  obtain ⟨z,hz,_⟩ := J.exists_positive nn
  have D : DifferentiableOn ℂ (fun w => twins Q (gap a) w - d) (strip a) :=
    J.exterior_diff.sub (differentiableOn_const _)
  have L : ∀ᶠ w in 𝓝 z, (twins Q (gap a) w - d).re = 0 := by
    filter_upwards [(lower_open _).eventually_mem hz] with w hw
    have H := J.flat nn _ (lower_into J.angle hw)
    rw [Complex.sub_re,Complex.ofReal_re,J.other w hw (by rw [H];exact one_ne_zero),
      H,max_eq_left zero_le_one,mul_one,sub_self]
  have H := const_of_real (strip_open a) (strip_convex a) D hz.1 L 0 (by simp [strip,J.angle.pos])
  have e := (congrArg Complex.re H).trans L.self_of_nhds
  rwa [Complex.sub_re,Complex.ofReal_re,sub_eq_zero] at e

end Join
end Scaling
end KiwiLean.R406
