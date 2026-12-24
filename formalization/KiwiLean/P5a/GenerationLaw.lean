module

public import KiwiLean.P5a.OffspringBand
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Band estimates on a probability space

The counts of generation sizes need not be given on the canonical product
space. Independence and their singleton probabilities identify the joint
law. We use the countable pushforward measure to transfer the series
computations to integrals, keeping the integrability proofs.
-/

@[expose] public section

namespace KiwiLean.P5a

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a n : ℕ}

/-- Joint probabilities for independent counts with the generation law. -/
theorem generation_band_law (Z : Fin n → Ω → ℕ) (hi : iIndepFun Z μ)
    (_hm : ∀ i, Measurable (Z i))
    (hl : ∀ i j, μ.real {ω | Z i ω = j} = generationMass a j) :
    ∀ x : Fin n → ℕ, μ.real {ω | (fun i => Z i ω) = x} = bandMass a n x := by
  intro x
  let S (i : Fin n) := {ω | Z i ω = x i}
  have hS : {ω | (fun i => Z i ω) = x} = ⋂ i, S i := by
    ext ω
    simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]
  have hp := hi.meas_iInter (s := S) (fun i => ⟨{x i}, measurableSet_singleton _, rfl⟩)
  rw [hS, measureReal_def, hp, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => hl i (x i)

variable [IsProbabilityMeasure μ]

/-- Transfer a summable statistic from the explicit band law. This version
also works when only the law of the full tuple has been identified. -/
theorem generation_band_integral (Y : Ω → Fin n → ℕ) (hm : Measurable Y)
    (hl : ∀ x, μ.real {ω | Y ω = x} = bandMass a n x)
    (f : (Fin n → ℕ) → ℝ) {s : ℝ} (hs : HasSum (fun x => bandMass a n x * f x) s) :
    Integrable (fun ω => f (Y ω)) μ ∧ (∫ ω, f (Y ω) ∂μ) = s := by
  have hd (x : Fin n → ℕ) : (μ.map Y).real {x} = bandMass a n x := by
    rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton _)]
    exact hl x
  have hi : Integrable f (μ.map Y) := by
    rw [← Measure.sum_smul_dirac (μ.map Y)]
    apply integrable_sum_dirac (fun i => measure_ne_top _ _)
    refine hs.summable.abs.congr fun i => ?_
    rw [abs_mul, abs_of_nonneg ((offspring_band_moments a n).nonneg _), Real.norm_eq_abs]
    rw [← hd, measureReal_def]
  refine ⟨hi.comp_measurable hm, ?_⟩
  rw [← integral_map hm.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_countable hi]
  simp only [hd, smul_eq_mul, hs.tsum_eq]

/-- Expected positive gain on a band of at least `a` independent trees. -/
theorem generation_band_gain (Z : Fin n → Ω → ℕ) (hi : iIndepFun Z μ)
    (hm : ∀ i, Measurable (Z i))
    (hl : ∀ i j, μ.real {ω | Z i ω = j} = generationMass a j)
    (ha : 1 ≤ a) (han : a ≤ n) :
    Integrable (fun ω => max (bandSum n (fun i => Z i ω)) 0) μ ∧
    √((n : ℝ) * a) / 16 ≤ (∫ ω, max (bandSum n (fun i => Z i ω)) 0 ∂μ) ∧
      (∫ ω, max (bandSum n (fun i => Z i ω)) 0 ∂μ) ≤ √((n : ℝ) * a) := by
  obtain ⟨hint, he⟩ := generation_band_integral (fun ω i => Z i ω) (Measurable.of_eval hm)
    (generation_band_law Z hi hm hl) (fun x => max (bandSum n x) 0)
    (offspring_band_moments a n).positive_part.summable.hasSum
  refine ⟨hint, ?_⟩
  rw [he]
  exact offspring_band_gain a n ha han

/-- Unconditional second moment of the centered band statistic. -/
theorem generation_band_second (Z : Fin n → Ω → ℕ) (hi : iIndepFun Z μ)
    (hm : ∀ i, Measurable (Z i))
    (hl : ∀ i j, μ.real {ω | Z i ω = j} = generationMass a j) :
    Integrable (fun ω => (bandSum n (fun i => Z i ω)) ^ 2) μ ∧
      (∫ ω, (bandSum n (fun i => Z i ω)) ^ 2 ∂μ) = 2 * a * n :=
  generation_band_integral (fun ω i => Z i ω) (Measurable.of_eval hm)
    (generation_band_law Z hi hm hl) (fun x => bandSum n x ^ 2)
    (offspring_band_moments a n).second

/-- The expected centered statistic vanishes before taking the positive part. -/
theorem generation_band_centered (Z : Fin n → Ω → ℕ) (hi : iIndepFun Z μ)
    (hm : ∀ i, Measurable (Z i))
    (hl : ∀ i j, μ.real {ω | Z i ω = j} = generationMass a j) :
    Integrable (fun ω => bandSum n (fun i => Z i ω)) μ ∧
      (∫ ω, bandSum n (fun i => Z i ω) ∂μ) = 0 :=
  generation_band_integral (fun ω i => Z i ω) (Measurable.of_eval hm)
    (generation_band_law Z hi hm hl) (bandSum n) (offspring_band_moments a n).centered

/-- The second moment bound also holds for the positive part used by the query. -/
theorem generation_band_gain_second (Z : Fin n → Ω → ℕ) (hi : iIndepFun Z μ)
    (hm : ∀ i, Measurable (Z i))
    (hl : ∀ i j, μ.real {ω | Z i ω = j} = generationMass a j) :
    Integrable (fun ω => (max (bandSum n (fun i => Z i ω)) 0) ^ 2) μ ∧
      (∫ ω, (max (bandSum n (fun i => Z i ω)) 0) ^ 2 ∂μ) ≤ 2 * a * n := by
  obtain ⟨hint, he⟩ := generation_band_second Z hi hm hl
  let f := fun ω => (max (bandSum n (fun i => Z i ω)) 0) ^ 2
  have hbound (ω) : f ω ≤ bandSum n (fun i => Z i ω) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hf : Integrable f μ := by
    have hY : Measurable (fun ω i => Z i ω) := Measurable.of_eval hm
    have hm' : Measurable f :=
      (measurable_of_countable (fun x => (max (bandSum n x) 0) ^ 2)).comp hY
    refine hint.mono' hm'.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ f ω from sq_nonneg _)]
    exact hbound ω
  exact ⟨hf, (integral_mono hf hint hbound).trans_eq he⟩

/-- Weighted exponential moment for a row of independent generation counts. -/
theorem generation_band_mgf (Z : Fin n → Ω → ℕ) (hi : iIndepFun Z μ)
    (hm : ∀ i, Measurable (Z i))
    (hl : ∀ i j, μ.real {ω | Z i ω = j} = generationMass a j)
    (ha : 1 ≤ a) (t : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1 / (4 * a : ℝ)) :
    Integrable (fun ω => exp (∑ i, t i * (Z i ω - 1 : ℝ))) μ ∧
      (∫ ω, exp (∑ i, t i * (Z i ω - 1 : ℝ)) ∂μ) ≤ exp (16 * a * ∑ i, t i ^ 2) := by
  obtain ⟨s, hs, hb⟩ := offspring_weighted_mgf a n ha t ht
  obtain ⟨hint, he⟩ := generation_band_integral (fun ω i => Z i ω) (Measurable.of_eval hm)
    (generation_band_law Z hi hm hl) (fun x => exp (∑ i, t i * (x i - 1 : ℝ))) hs
  exact ⟨hint, he.trans_le hb⟩

end KiwiLean.P5a
