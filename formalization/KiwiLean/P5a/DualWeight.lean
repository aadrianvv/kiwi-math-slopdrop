import KiwiLean.P5a.DualMinor
import KiwiLean.P5a.DualMix

/-! Integrated clipping estimate. The two products in the loss term
each use one ordinary first moment and the opposite second moment. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
noncomputable section

def loss (f : ℝ → ℝ) (p : Proposal) :=
  (p.1*f (-p.1)) * p.2^2 + p.1^2 * (p.2*f p.2)

variable {A B : Measure ℝ} [IsFiniteMeasure A] [IsFiniteMeasure B]
  {m D : ℝ} {b : Proposal} {f : ℝ → ℝ}

theorem bounded_test {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hf : Measurable f) (hf' : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f μ := by
  refine (integrable_const 1).mono' hf.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  exact (Real.norm_of_nonneg (hf' x).1).le.trans (hf' x).2

theorem weighted_test {μ : Measure ℝ} (hi : Integrable (fun x ↦ x) μ)
    (hf : Measurable f) (hf' : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable (fun x ↦ x*f x) μ := by
  refine hi.norm.mono' (measurable_id.mul hf).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul,Real.norm_of_nonneg (hf' x).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (hf' x).2

theorem Balanced.loss_integral (h : Balanced A B m)
    (ha : Integrable (fun x ↦ x^2) A) (hb : Integrable (fun x ↦ x^2) B)
    (hf : Measurable f) (hf' : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable (loss f) (A.prod B) ∧
    (∫ p, loss f p ∂A.prod B) =
      (∫ a, a*f (-a) ∂A) * (∫ b, b^2 ∂B) + (∫ a, a^2 ∂A) * (∫ b, b*f b ∂B) := by
  have hn : Measurable (fun x ↦ f (-x)) := hf.comp measurable_neg
  have h₁ := (weighted_test h.first hn (fun x ↦ hf' (-x))).mul_prod hb
  have h₂ := ha.mul_prod (weighted_test h.second hf hf')
  refine ⟨h₁.add h₂,?_⟩
  unfold loss
  rw [integral_add h₁ h₂,integral_prod_mul (fun x ↦ x*f (-x)) (fun x ↦ x^2),
    integral_prod_mul (fun x ↦ x^2) (fun x ↦ x*f x)]

theorem Balanced.killed_test (h : Balanced A B m)
    (ha : Integrable (fun x ↦ x^2) A) (hb : Integrable (fun x ↦ x^2) B)
    (hD : 0 < D) (hl : D ≤ b.1) (hu : D ≤ b.2)
    (hf : Measurable f) (hf' : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hleft : ∀ x, x ≤ -b.1 → f x = 0) (hright : ∀ x, b.2 ≤ x → f x = 0) :
    (∫ p, quote f p p ∂biased A B m) -
      ((∫ a, a*f (-a) ∂A) * (∫ b, b^2 ∂B) + (∫ a, a^2 ∂A) * (∫ b, b*f b ∂B)) / (m*D^2) ≤
      (∫ p, quote f (clipped p b) (clipped p b) ∂biased A B m) ∧
    (∫ p, quote f (clipped p b) (clipped p b) ∂biased A B m) ≤ ∫ p, quote f p p ∂biased A B m := by
  let : IsProbabilityMeasure (biased A B m) := h.probability
  have hlive : live b := ⟨hD.trans_le hl,hD.trans_le hu⟩
  have hcl : Measurable (fun p ↦ clipped p b) :=
    (measurable_fst.min measurable_const).prodMk (measurable_snd.min measurable_const)
  have hc : Measurable (fun p ↦ quote f (clipped p b) (clipped p b)) := quote_meas hf hcl hcl
  have hq : Measurable (fun p ↦ quote f p p) := quote_meas hf measurable_id measurable_id
  have hp (p : Proposal) (hw : live p) : live (clipped p b) :=
    ⟨lt_min hw.1 hlive.1,lt_min hw.2 hlive.2⟩
  have hi {g : Proposal → ℝ} (hg : Measurable g)
      (hg' : ∀ p, live p → 0 ≤ g p ∧ g p ≤ 1) :
      Integrable g (biased A B m) := by
    refine (integrable_const 1).mono' hg.aestronglyMeasurable ?_
    exact h.live_biased.mono fun p hw ↦ (Real.norm_of_nonneg (hg' p hw).1).le.trans (hg' p hw).2
  refine ⟨?_,integral_mono_ae (hi hc fun p hw ↦ quote_bounds hf' _ (hp p hw))
    (hi hq fun _ hw ↦ quote_bounds hf' _ hw)
    (h.live_biased.mono fun _ hw ↦ clip_upper hw hlive (fun x ↦ (hf' x).1) hleft hright)⟩
  obtain ⟨hiL,heL⟩ := h.loss_integral ha hb hf hf'
  let d (p : Proposal) := ENNReal.ofReal ((p.1+p.2)/m)
  have hd : Measurable d := by unfold d; fun_prop
  have hn : ∀ᵐ p ∂A.prod B, d p < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hr {g : Proposal → ℝ} (hg : Measurable g)
      (hg' : ∀ p, live p → 0 ≤ g p ∧ g p ≤ 1) :
      Integrable (fun p ↦ (d p).toReal • g p) (A.prod B) := by
    have hh := ((h.first.comp_fst (ν := B)).add (h.second.comp_snd (μ := A))).div_const m
    refine hh.mono (hd.ennreal_toReal.smul hg).aestronglyMeasurable ?_
    filter_upwards [h.live_prod] with p hw
    have hm := h.pos
    have hs := div_nonneg (add_pos hw.1 hw.2).le hm.le
    change ‖(d p).toReal • g p‖ ≤ ‖(p.1+p.2)/m‖
    rw [smul_eq_mul,show (d p).toReal = (p.1+p.2)/m from ENNReal.toReal_ofReal hs,
      norm_mul,Real.norm_of_nonneg (hg' p hw).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hg' p hw).2
  have hiq := hr hq fun _ hw ↦ quote_bounds hf' _ hw
  have hic := hr hc fun p hw ↦ quote_bounds hf' _ (hp p hw)
  unfold biased
  rw [integral_withDensity_eq_integral_toReal_smul hd hn,
    integral_withDensity_eq_integral_toReal_smul hd hn,← heL,← integral_div,
    ← integral_sub hiq (hiL.div_const _)]
  refine integral_mono_ae (hiq.sub' (hiL.div_const _)) hic ?_
  filter_upwards [h.live_prod] with p hw
  have hm := h.pos
  have hpos := add_pos hw.1 hw.2
  have he := clip_minor hw hD hl hu (fun x ↦ (hf' x).1) hleft hright
  change (d p).toReal • quote f p p - loss f p / (m*D^2) ≤
    (d p).toReal • quote f (clipped p b) (clipped p b)
  simp only [smul_eq_mul,show (d p).toReal = (p.1+p.2)/m from
    ENNReal.toReal_ofReal (by positivity)]
  rw [show quote f p p = (p.2 * f (-p.1) + p.1 * f p.2) / (p.1+p.2) by rfl,loss]
  field_simp
  field_simp at he
  linarith only [he]

#print axioms Balanced.killed_test
end
end KiwiLean.P5a.Crossing.Dual
