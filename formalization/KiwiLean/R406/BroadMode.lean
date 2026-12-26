import KiwiLean.R406.CoupledLimit
import KiwiLean.R406.BroadConnect

/-! Symmetrizing the principal logarithmic limit gives a real analytic
function on the real axis. At a sign change its values on the two
internal rays add to zero by analytic continuation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Scaling

namespace Transfer

def reflect (P : ℂ → ℂ) (z : ℂ) := P z + conj (P (conj z))

lemma reflect_re (P : ℂ → ℂ) (z : ℂ) :
    (reflect P z).re = (P z).re + (P (conj z)).re := by
  rw [reflect,Complex.add_re,Complex.conj_re]

lemma reflect_symm (P : ℂ → ℂ) (z : ℂ) :
    reflect P (conj z) = conj (reflect P z) := by
  simp [reflect,add_comm]

lemma reflect_diff {P : ℂ → ℂ} {b : ℝ} (D : DifferentiableOn ℂ P (strip b)) :
    DifferentiableOn ℂ (reflect P) (strip b) := by
  apply D.add
  exact fun z hz => (differentiableAt_conj_conj_iff.mpr (D.differentiableAt
    ((strip_open b).mem_nhds (by simpa [strip] using hz : conj z ∈ strip b)))).differentiableWithinAt

structure Mode (a d : ℝ) (P : ℂ → ℂ) : Prop where
  angle : Broad a
  dp : 1 < d
  dq : d * gap a < π
  diff : DifferentiableOn ℂ P (strip π)
  symm : ∀ z, P (conj z) = conj (P z)
  upper : ∀ z ∈ strip π, (P z).re ≤ 2*(exp ((1/2)*z.re)+exp (d*z.re))
  zero : ∀ x : ℝ, (P (slide (gap a) x)).re = 0

namespace Mode
variable {a d : ℝ} {P : ℂ → ℂ} (S : Mode a d P)
include S

lemma axis (x : ℝ) : P x = ((P x).re:ℂ) := by
  have H := congrArg Complex.im (S.symm x)
  rw [Complex.conj_ofReal,Complex.conj_im] at H
  exact Complex.ext rfl (by rw [Complex.ofReal_im];linarith)

lemma anti : ∀ z ∈ strip a, twins P (gap a) z = 0 := by
  have p := S.angle
  apply real_identity p.pos
  · apply DifferentiableOn.add
    · exact S.diff.comp (slide_diff _).differentiableOn
        (fun z hz => (both_inside hz p.gap_pos.le (by unfold gap;ring)).1)
    exact S.diff.comp (slide_diff _).differentiableOn
      (fun z hz => (both_inside hz p.gap_pos.le (by unfold gap;ring)).2)
  intro x
  have e := S.symm (slide (gap a) x)
  rw [slide_conj,Complex.conj_ofReal] at e
  rw [twins,e,Complex.add_conj,S.zero,mul_zero,Complex.ofReal_zero]

lemma majorant (z : ℂ) (hz : z ∈ strip π) :
    (P z).re ≤ 4*(1 + exp (d*z.re)) := by
  apply (S.upper _ hz).trans
  rcases le_total z.re 0 with h|h
  · linarith [exp_le_one_iff.mpr (by linarith : 1/2*z.re ≤ 0),exp_pos (d*z.re)]
  linarith [exp_le_exp.mpr (show 1/2*z.re ≤ d*z.re by nlinarith [S.dp]),exp_pos (d*z.re)]

lemma axis_bound (x : ℝ) : ‖P x‖ ≤ 4*(1 + exp (d*x)) := by
  conv_lhs => rw [S.axis]
  rw [Complex.norm_real,norm_eq_abs]
  refine abs_le.mpr ⟨?_,by simpa using S.majorant _ (real_mem x)⟩
  let z := slide (gap a) x
  have H : z ∈ strip a := by
    change |(slide (gap a) x).im| < a
    rw [slide_im,Complex.ofReal_im,zero_add,abs_of_pos S.angle.gap_pos]
    exact S.angle.gap_small.trans S.angle.lo
  have K := S.anti _ H
  have E : slide (-gap a) z = x := by simp [z,slide]
  rw [twins,E] at K
  have L := S.majorant _ (both_inside H S.angle.gap_pos.le (by unfold gap;ring)).1
  rw [eq_neg_of_add_eq_zero_left K,Complex.neg_re] at L
  have T : (slide (gap a) z).re = x := by simp [z,slide]
  rw [T] at L
  linarith

end Mode
end Transfer
end KiwiLean.R406
