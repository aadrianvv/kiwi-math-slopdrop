import KiwiLean.P5a.LaunchInfluence
import KiwiLean.P5a.DualCenter

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

variable {A B : Measure ℝ} [IsFiniteMeasure A] [IsFiniteMeasure B] {z : ℝ}

/-- The size bias and the extra minimum use only two moments on each
side, never a third moment of either marginal. -/
theorem envelope_ineq (hp : live p) :
    envelope p * (p.1+p.2) ≤ 2*((1+p.1)^2*(1+p.2)^2) := by
  have ha := hp.1
  have hb := hp.2
  have h : (1+min p.1 p.2)*(p.1+p.2) ≤ 2*((1+p.1)*(1+p.2)) := by
    rcases le_total p.1 p.2 with he | he
    · rw [min_eq_left he]
      nlinarith [mul_le_mul_of_nonneg_left he ha.le]
    · rw [min_eq_right he]
      nlinarith [mul_le_mul_of_nonneg_left he hb.le]
  unfold envelope
  rw [mul_assoc ((1+p.1)*(1+p.2))]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

theorem padded_square {ν : Measure ℝ} [IsFiniteMeasure ν]
    (ha : Integrable (fun x => x) ν) (hb : Integrable (fun x => x^2) ν) :
    Integrable (fun x => (1+x)^2) ν := by
  have he : (fun x : ℝ => (1+x)^2) = fun x => 1 + 2*x + x^2 := by funext; ring
  rw [he]
  exact ((integrable_const 1).add (ha.const_mul 2)).add hb

theorem biased_envelope (h : Balanced A B z)
    (ha : Integrable (fun x => x^2) A) (hb : Integrable (fun x => x^2) B) :
    Integrable envelope (biased A B z) := by
  let d (p : Proposal) := ENNReal.ofReal ((p.1+p.2)/z)
  have hd : Measurable d := by unfold d; fun_prop
  have hc := (padded_square h.first ha).mul_prod (padded_square h.second hb)
  change Integrable envelope ((A.prod B).withDensity d)
  rw [integrable_withDensity_iff hd (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  refine (hc.const_mul (2/z)).mono' (by unfold envelope d; fun_prop) ?_
  filter_upwards [h.live_prod] with p hp
  have hz := h.pos
  have h₀ : 0 < (p.1+p.2)/z := div_pos (add_pos hp.1 hp.2) hz
  change ‖envelope p * (ENNReal.ofReal ((p.1+p.2)/z)).toReal‖ ≤
    2/z * ((1+p.1)^2*(1+p.2)^2)
  rw [ENNReal.toReal_ofReal h₀.le,Real.norm_of_nonneg (mul_pos (envelope_pos hp) h₀).le,
    ← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (envelope_ineq hp) hz.le

theorem canonical_envelope {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : Integrable (fun x => x^2) μ) (h : Balanced (negPart μ) (posPart μ) z) :
    Integrable envelope (biased (negPart μ) (posPart μ) z) := by
  refine biased_envelope h ?_ hs.integrableOn
  unfold negPart
  have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
  rw [integrable_map_measure hm.aestronglyMeasurable
    (measurable_neg : Measurable (fun x : ℝ => -x)).aemeasurable]
  have h₂ : Integrable (fun x => x^2) (μ.restrict (Iic 0)) := hs.integrableOn
  simpa [Function.comp_def] using h₂

end
end KiwiLean.P5a.Crossing.Dual.Launch