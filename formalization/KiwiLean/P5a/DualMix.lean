import KiwiLean.P5a.DualSingle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The two-sided proposal mixture. The negative and positive halves
of the target law are supplied as positive-distance submeasures. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
noncomputable section

def biased (A B : Measure ℝ) (m : ℝ) : Measure Proposal :=
  (A.prod B).withDensity (fun p ↦ ENNReal.ofReal ((p.1+p.2)/m))

structure Balanced (A B : Measure ℝ) (m : ℝ) : Prop where
  pos : 0 < m
  left : ∀ᵐ a ∂A, 0 < a
  right : ∀ᵐ b ∂B, 0 < b
  first : Integrable (fun x ↦ x) A
  second : Integrable (fun x ↦ x) B
  meanA : (∫ a, a ∂A) = m
  meanB : (∫ b, b ∂B) = m
  total : A.real Set.univ + B.real Set.univ = 1

namespace Balanced
variable {A B : Measure ℝ} {m : ℝ} (h : Balanced A B m)
include h

variable [IsFiniteMeasure B]

theorem live_prod : ∀ᵐ p ∂A.prod B, live p := by
  apply (Measure.ae_prod_iff_ae_ae (measurable_live measurable_id)).mpr
  exact h.left.mono fun _ ha ↦ h.right.mono fun _ hb ↦ ⟨ha,hb⟩

theorem live_biased : ∀ᵐ p ∂biased A B m, live p :=
  (withDensity_absolutelyContinuous _ _).ae_le h.live_prod

variable [IsFiniteMeasure A]

theorem quote_integral {f : ℝ → ℝ} (ha : Integrable (fun x ↦ f (-x)) A)
    (hb : Integrable f B) :
    (∫ p, quote f p p ∂biased A B m) = (∫ a, f (-a) ∂A) + ∫ b, f b ∂B := by
  let d (p : Proposal) := ENNReal.ofReal ((p.1+p.2)/m)
  have hd : Measurable d := by unfold d; fun_prop
  have he : (fun p ↦ (d p).toReal • quote f p p) =ᵐ[A.prod B]
      fun p ↦ (f (-p.1)*p.2 + p.1*f p.2) / m := by
    filter_upwards [h.live_prod] with p hp
    have hh := add_pos hp.1 hp.2
    have hm := h.pos
    rw [smul_eq_mul,quote,show (d p).toReal = (p.1+p.2)/m from
      ENNReal.toReal_ofReal (by positivity)]
    field_simp
  change (∫ p, quote f p p ∂(A.prod B).withDensity d) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top)),integral_congr_ae he,integral_div,
    integral_add (ha.mul_prod h.second) (h.first.mul_prod hb),
    integral_prod_mul (fun x ↦ f (-x)) (fun x ↦ x),integral_prod_mul (fun x ↦ x) f,
    h.meanA,h.meanB]
  rw [div_eq_iff h.pos.ne']
  ring

theorem probability : IsProbabilityMeasure (biased A B m) := by
  have he := h.quote_integral (f := fun _ ↦ 1) (integrable_const _) (integrable_const _)
  have hh : (fun p ↦ quote (fun _ ↦ 1) p p) =ᵐ[biased A B m] fun _ ↦ (1:ℝ) := by
    filter_upwards [h.live_biased] with p hp
    simp [quote,add_comm p.2 p.1,(add_pos hp.1 hp.2).ne']
  rw [integral_congr_ae hh,integral_const,integral_const,integral_const] at he
  simp only [smul_eq_mul,mul_one,h.total] at he
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp he⟩

theorem singleLaw_test {S : Set ℝ} (hs : MeasurableSet S) :
    (singleLaw (biased A B m)).real S = A.real ((fun a ↦ -a) ⁻¹' S) + B.real S := by
  let : IsProbabilityMeasure (biased A B m) := h.probability
  have hn := hs.preimage (measurable_neg : Measurable (fun x : ℝ ↦ -x))
  have he : (fun x : ℝ ↦ S.indicator (fun _ ↦ (1:ℝ)) (-x)) =
      ((fun a ↦ -a) ⁻¹' S).indicator (fun _ ↦ (1:ℝ)) := by
    funext x
    by_cases hx : -x ∈ S
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (show x ∈ (fun a ↦ -a) ⁻¹' S from hx)]
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem
        (show x ∉ (fun a ↦ -a) ⁻¹' S from hx)]
  rw [← fresh_price h.live_biased hs,h.quote_integral _ ((integrable_const _).indicator hs),
    he]
  · exact congrArg₂ (· + ·) (integral_indicator_one hn) (integral_indicator_one hs)
  · rw [he]
    exact (integrable_const _).indicator hn

end Balanced
#print axioms Balanced.probability
#print axioms Balanced.singleLaw_test
end
end KiwiLean.P5a.Crossing.Dual
