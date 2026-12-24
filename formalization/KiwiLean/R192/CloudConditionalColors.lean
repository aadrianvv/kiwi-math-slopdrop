import KiwiLean.R192.CountableMarkedThinning
import KiwiLean.R192.StableJumpScaling

/-!
# R192 §1 (2): the conditional color field

The markers used by the actual pooled-cloud construction, flattened
across strata and padded positions, have the genuine countable
Bernoulli product law independently of any measurable readout of the
uncolored cloud. The intensity split uses the literal stable rate.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace KiwiLean.R192.CloudConditionalColors

open PositiveStableLaw SigmaFinitePoissonLaplace PaddedMarkedThinning StableJumpScaling

/-- The same color variables read by `splitCloud`, with both indices
kept and no random truncation before the independence assertion. -/
def labelField (labels : ℕ → Set ℕ) (z : ℕ × ℕ) : Prop := z.2 ∈ labels z.1

private theorem measurable_rowMembership : Measurable (fun s : Set ℕ => fun k : ℕ => k ∈ s) :=
  MeasurableEquiv.setOfPred.symm.measurable

theorem measurable_labelField : Measurable labelField :=
  Measurable.of_eval (fun z => (measurable_pi_apply z.2).comp
    (measurable_rowMembership.comp (measurable_pi_apply z.1)))

private theorem rowMembership_law (p : I) :
    (labelsLaw p).map (fun s : Set ℕ => fun k : ℕ => k ∈ s) =
      Measure.infinitePi (fun _ : ℕ => bernoulliMeasure True False p) := by
  have mk : Measurable (fun h : ℕ → Prop => {k | h k}) := MeasurableEquiv.setOfPred.measurable
  unfold labelsLaw
  rw [setBernoulli_eq_map, Measure.map_map measurable_rowMembership mk]
  change (Measure.infinitePi (fun _ : ℕ => bernoulliMeasure True False p)).map id = _
  rw [Measure.map_id]

theorem labelField_law (p : I) :
    (Measure.infinitePi (fun _ : ℕ => labelsLaw p)).map labelField =
      Measure.infinitePi (fun _ : ℕ × ℕ => bernoulliMeasure True False p) := by
  let e := MeasurableEquiv.curry ℕ ℕ Prop
  let f (labels : ℕ → Set ℕ) (n k : ℕ) : Prop := k ∈ labels n
  have fm : Measurable f := Measurable.of_eval (fun n =>
    measurable_rowMembership.comp (measurable_pi_apply n))
  have he : labelField = e.symm ∘ f := rfl
  rw [he, ← Measure.map_map e.symm.measurable fm,
    Measure.infinitePi_map_pi _ (fun _ => measurable_rowMembership)]
  simp_rw [rowMembership_law]
  exact Measure.infinitePi_map_curry_symm (fun _ _ => bernoulliMeasure True False p)

/-- Independence from any measurable information that forgets the
labels, including the entire original cloud. This presents
conditioning by an exact joint product law. -/
theorem readout_labels_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) {f : X → Y} (fm : Measurable f) (p : I) :
    (P.prod (Measure.infinitePi (fun _ : ℕ => labelsLaw p))).map (Prod.map f labelField) =
      (P.map f).prod (Measure.infinitePi (fun _ : ℕ × ℕ => bernoulliMeasure True False p)) := by
  rw [← Measure.map_prod_map _ _ fm measurable_labelField, labelField_law]

/-- The conditional first-color probability splits the literally
pooled marked intensity into the two required scalar multiples.
These identities are measure equalities, not just scalar rates. -/
theorem pooled_intensity_colors {A : Type*} [MeasurableSpace A] (ν : Measure A) [SFinite ν]
    (α : ℝ) {r : ℝ} (hr : 0 < r) :
    let J := (jumpMeasure α).prod ν
    let P := J + Measure.map (Prod.map (fun t : ℝ => r * t) id) J
    let p := (stableFirstProb α r : ℝ)
    ENNReal.ofReal p • P = J ∧
      ENNReal.ofReal (1 - p) • P = Measure.map (Prod.map (fun t : ℝ => r * t) id) J := by
  dsimp
  rw [pooled_markedIntensity ν α hr, map_markedIntensity_mul ν α hr,
    smul_smul, smul_smul, stableFirstProb_real α hr]
  have q0 : 0 ≤ r ^ α := Real.rpow_nonneg hr.le _
  have den : 0 < 1 + r ^ α := by positivity
  have denENN : 1 + ENNReal.ofReal (r ^ α) = ENNReal.ofReal (1 + r ^ α) := by
    rw [ENNReal.ofReal_add zero_le_one q0, ENNReal.ofReal_one]
  have p0 : 0 ≤ 1 / (1 + r ^ α) := by positivity
  have q1 : 0 ≤ 1 - 1 / (1 + r ^ α) := by
    apply sub_nonneg.mpr
    simpa only [div_one] using (one_div_le_one_div_of_le zero_lt_one (le_add_of_nonneg_right q0))
  rw [denENN, ← ENNReal.ofReal_mul p0, ← ENNReal.ofReal_mul q1]
  have fir : 1 / (1 + r ^ α) * (1 + r ^ α) = 1 := by field_simp
  have sec : (1 - 1 / (1 + r ^ α)) * (1 + r ^ α) = r ^ α := by
    field_simp
    ring
  rw [fir, sec, ENNReal.ofReal_one, one_smul]
  exact ⟨rfl, rfl⟩

private theorem stratumIntensity {A : Type*} [MeasurableSpace A] [Nonempty A]
    (m : Measure A) [SigmaFinite m] (n : ℕ) :
    (stratumRate m n : ℝ≥0∞) • stratumLaw m n = m.restrict (stratum m n) := by
  unfold stratumRate stratumLaw
  rw [ENNReal.coe_toNNReal (stratum_lt_top m n).ne]
  by_cases h : m (stratum m n) = 0
  · rw [ite_eq_left h, h, zero_smul, Measure.restrict_eq_zero.mpr h]
  · rw [ite_eq_right h, ProbabilityTheory.cond, smul_smul,
      ENNReal.mul_inv_cancel h (stratum_lt_top m n).ne, one_smul]

/-- The two complete colored sample laws really have the two
claimed intensity restrictions on their shared physical strata. -/
theorem color_stratum_intensities {A : Type*} [MeasurableSpace A] [Nonempty A]
    (m : Measure A) [SigmaFinite m] (p : I) (n : ℕ) :
    (FinitePoissonSplit.firstRate (stratumRate m n) p : ℝ≥0∞) • stratumLaw m n =
      (ENNReal.ofReal (p : ℝ) • m).restrict (stratum m n) ∧
    (FinitePoissonSplit.secondRate (stratumRate m n) p : ℝ≥0∞) • stratumLaw m n =
      (ENNReal.ofReal (1 - (p : ℝ)) • m).restrict (stratum m n) := by
  let R := stratumRate m n
  have leftFactor : (FinitePoissonSplit.firstRate R p : ℝ≥0∞) =
      ENNReal.ofReal (p : ℝ) * (R : ℝ≥0∞) := by
    rw [ENNReal.coe_nnreal_eq (FinitePoissonSplit.firstRate R p), ENNReal.coe_nnreal_eq R]
    change ENNReal.ofReal ((R : ℝ) * (p : ℝ)) = _
    rw [mul_comm, ENNReal.ofReal_mul p.2.1]
  have rightFactor : (FinitePoissonSplit.secondRate R p : ℝ≥0∞) =
      ENNReal.ofReal (1 - (p : ℝ)) * (R : ℝ≥0∞) := by
    rw [ENNReal.coe_nnreal_eq (FinitePoissonSplit.secondRate R p), ENNReal.coe_nnreal_eq R]
    change ENNReal.ofReal ((R : ℝ) * (1 - (p : ℝ))) = _
    rw [mul_comm, ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2)]
  change (FinitePoissonSplit.firstRate R p : ℝ≥0∞) • stratumLaw m n = _ ∧
    (FinitePoissonSplit.secondRate R p : ℝ≥0∞) • stratumLaw m n = _
  simp only [leftFactor, rightFactor, ← smul_smul, Measure.restrict_smul, R, stratumIntensity, and_self]

end KiwiLean.R192.CloudConditionalColors
