module

public import KiwiLean.Wave36_4Support.Wave36_4InversionLaw
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

open scoped ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set
namespace KiwiLean.Wave36_4

abbrev PermSample (n : ℕ) := Equiv.Perm (Fin (n+1))

noncomputable instance (n : ℕ) : MeasurableSpace (PermSample n) := ⊤
instance (n : ℕ) : DiscreteMeasurableSpace (PermSample n) := ⟨fun _ => trivial⟩

noncomputable def uniformPerm (n : ℕ) : Measure (PermSample n) := uniformOn univ

instance (n : ℕ) : IsProbabilityMeasure (uniformPerm n) :=
  inferInstanceAs (IsProbabilityMeasure (uniformOn (univ : Set (PermSample n))))

noncomputable def permutationPair (n : ℕ) (σ : PermSample n) : ℝ × ℝ :=
  (((rightmost σ).val+1:ℝ) / Real.sqrt (n+1),
    (minimumValue σ:ℝ) / Real.sqrt (n+1))

noncomputable def permutationUpper (n : ℕ) (σ : PermSample n) : ℝ :=
  (maximumValue σ:ℝ) / Real.sqrt (n+1)

theorem permutationPair_measurable (n : ℕ) : Measurable (permutationPair n) :=
  Measurable.of_discrete

theorem uniformPerm_count (n : ℕ) :
    uniformPerm n = ((n+1).factorial : ℝ≥0∞)⁻¹ • Measure.count := by
  ext s hs
  rw [uniformPerm,uniformOn_univ, Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  congr 2
  rw [Fintype.card_perm,Fintype.card_fin]

theorem uniformPerm_integral (n : ℕ) (f : PermSample n → ℝ) :
    (∫ σ, f σ ∂uniformPerm n) = (∑ σ, f σ) / (n+1).factorial := by
  rw [uniformPerm_count,integral_smul_measure,integral_count]
  simp [div_eq_mul_inv,mul_comm]

theorem permutationUpper_map (n : ℕ) :
    (uniformPerm n).map (permutationUpper n) =
      (uniformPerm n).map (fun σ => (permutationPair n σ).1) := by
  have hU : Measurable (permutationUpper n) := Measurable.of_discrete
  have hR : Measurable (fun σ => (permutationPair n σ).1) := Measurable.of_discrete
  ext s hs
  rw [Measure.map_apply hU hs,Measure.map_apply hR hs,uniformPerm_count]
  simp only [Measure.smul_apply,smul_eq_mul]
  congr 1
  have H (k : Set (PermSample n)) : Measure.count k = ↑((k.toFinite).toFinset.card) := by
    exact Measure.count_apply_finite k k.toFinite
  rw [H,H]
  congr 1
  apply Finset.card_bij (fun σ _ => σ.symm)
  · intro σ hσ
    simpa [permutationUpper,permutationPair,maximumValue] using hσ
  · intro σ _ ρ _ h
    simpa using congrArg Equiv.symm h
  · intro σ hσ
    refine ⟨σ.symm,?_,by simp⟩
    simpa [permutationUpper,permutationPair,maximumValue] using hσ

/-- Only the law of each pair matters: the almost-sure coupling can live
on a different space from the literal uniform permutations. -/
theorem transfer_to_uniform_permutations {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ × ℝ} {Z : Ω → ℝ × ℝ}
    (h : TendstoInDistribution X atTop Z (fun _ => μ) μ)
    (hLaw : ∀ n, μ.map (X n) = (uniformPerm n).map (permutationPair n)) :
    TendstoInDistribution permutationPair atTop Z uniformPerm μ := by
  refine ⟨fun n => (permutationPair_measurable n).aemeasurable, h.aemeasurable_limit,?_⟩
  apply h.tendsto.congr
  intro n
  exact Subtype.ext (hLaw n)

theorem uniformPerm_first_mean (n : ℕ) :
    (∫ σ, (permutationPair n σ).1 ∂uniformPerm n) =
      expectedRightmostTotal (n+1) / Real.sqrt (n+1) := by
  rw [uniformPerm_integral]
  unfold expectedRightmostTotal expectedRightmost
  rw [dite_eq_left (show n+1 ≠ 0 by omega)]
  simp only [permutationPair]
  rw [← Finset.sum_div]
  ring

theorem uniformPerm_first_mean_tendsto
    (hc : Antitone (fun n => expectedLengthLIS (n+1)-expectedLengthLIS n))
    (hf : Tendsto (fun n => expectedLengthLIS n/Real.sqrt n) atTop (𝓝 2)) :
    Tendsto (fun n => ∫ σ, (permutationPair n σ).1 ∂uniformPerm n) atTop (𝓝 1) := by
  simp only [uniformPerm_first_mean]
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (expectedRightmost_normalized_tendsto hc hf).comp (tendsto_add_atTop_nat 1)

#print axioms uniformPerm_first_mean_tendsto
#print axioms permutationUpper_map
#print axioms transfer_to_uniform_permutations
end KiwiLean.Wave36_4
