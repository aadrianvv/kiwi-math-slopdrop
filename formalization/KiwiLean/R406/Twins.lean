import KiwiLean.R406.StripShape
import KiwiLean.R406.AngleBasics
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Shifted pairs of the analytic scaling limit, including continuation
of the relation with opposite signs across the middle line. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

def slide (a : ℝ) (z : ℂ) : ℂ := z + a*Complex.I
def twins (P : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ := P (slide a z) + P (slide (-a) z)

lemma slide_im (a : ℝ) (z : ℂ) : (slide a z).im = z.im + a := by simp [slide]

lemma slide_add (a b : ℝ) (z : ℂ) : slide a (slide b z) = slide (a+b) z := by
  simp only [slide,Complex.ofReal_add]
  ring

lemma slide_conj (a : ℝ) (z : ℂ) : conj (slide a z) = slide (-a) (conj z) := by
  simp [slide]

lemma slide_diff (a : ℝ) : Differentiable ℂ (slide a) := differentiable_id.add_const _

lemma slide_cont (a : ℝ) : Continuous (slide a) := (slide_diff _).continuous

lemma slide_mem {z : ℂ} {a b : ℝ} (hz : z ∈ strip b) (ab : |a|+b ≤ π) :
    slide a z ∈ strip π := by
  change |(slide a z).im| < π
  rw [slide_im,add_comm]
  exact (abs_add_le ..).trans_lt ((add_lt_add_right (show |z.im| < b from hz) _).trans_le ab)

lemma strip_mono {a b : ℝ} (h : a ≤ b) : strip a ⊆ strip b :=
  fun z hz => lt_of_lt_of_le (show |z.im| < a from hz) h

lemma real_identity {P : ℂ → ℂ} {a : ℝ} (ap : 0 < a)
    (diff : DifferentiableOn ℂ P (strip a)) (zero : ∀ x : ℝ, P x = 0) :
    ∀ z ∈ strip a, P z = 0 := by
  have E : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (s := ({0}ᶜ : Set ℝ)) (x := (0:ℝ)) (t := ({0}ᶜ : Set ℂ)) (fun x h => by simpa using h))
  have D := diff.analyticOnNhd (strip_open a)
  have H := D.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (strip_convex a).isPreconnected (show (0:ℂ) ∈ strip a by simp [strip,ap])
    (E.frequently (Eventually.of_forall zero).frequently)
  exact fun _ hz => H hz

namespace Shape
variable {P : ℂ → ℂ} (S : Shape P)
include S

lemma twin_symm (a : ℝ) (z : ℂ) : twins P a (conj z) = conj (twins P a z) := by
  simp only [twins,map_add,←S.symm,slide_conj,neg_neg,add_comm]

lemma twin_real (a x : ℝ) : (twins P a x).im = 0 := by
  have H := congrArg Complex.im (S.twin_symm a x)
  rw [Complex.conj_ofReal,Complex.conj_im] at H
  linarith

lemma twin_re (a x : ℝ) : (twins P a x).re = 2 * (P (slide a x)).re := by
  have e := S.symm (slide a x)
  rw [slide_conj,Complex.conj_ofReal] at e
  rw [twins,e,Complex.add_re,Complex.conj_re,two_mul]

lemma twin_diff {a b : ℝ} (ap : 0 ≤ a) (ab : a+b = π) :
    DifferentiableOn ℂ (twins P a) (strip b) := by
  apply DifferentiableOn.add
  · exact S.diff.comp (slide_diff a).differentiableOn
      (fun z hz => slide_mem hz (by rw [abs_of_nonneg ap,ab]))
  · exact S.diff.comp (slide_diff (-a)).differentiableOn
      (fun z hz => slide_mem hz (by rw [abs_neg,abs_of_nonneg ap,ab]))

lemma anti {a : ℝ} (p : OpenGap a) (zero : ∀ x : ℝ, (P (slide (gap a) x)).re = 0) :
    ∀ z ∈ strip a, twins P (gap a) z = 0 := by
  apply real_identity p.pos (S.twin_diff p.gap_pos.le (by unfold gap; ring))
  intro x
  exact Complex.ext (by rw [S.twin_re,zero,mul_zero,Complex.zero_re]) (S.twin_real _ _)

end Shape
end Scaling
end KiwiLean.R406
