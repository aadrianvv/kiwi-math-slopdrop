import KiwiLean.R192.StableBandSummability
import Mathlib.MeasureTheory.Integral.Pi

/-!
# R192: exact finite Poisson characteristic functional

For signed observables use the complex probability-generating
function and the unit-circle phase. This finite marked step is
needed for partition-independent matrix laws, beyond real
Laplace transforms restricted to rank-one tests.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace KiwiLean.R192.FiniteMarkedCharacteristic

open FiniteMarkedPoisson FiniteMarkedThinning PaddedMarkedThinning MarkedIntensityTransport
  StableBandSummability

/-- The exact Poisson probability-generating function at a complex
argument (the Poisson tails make the series absolutely convergent). -/
theorem integral_power_poisson_complex (r : ℝ≥0) (z : ℂ) :
    (∫ n : ℕ, z ^ n ∂poissonMeasure r) = Complex.exp ((r : ℂ) * (z - 1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = ∑' n : ℕ, (Real.exp (-(r : ℝ)) : ℂ) * (((r : ℂ) * z) ^ n / (n.factorial : ℂ)) := by
      apply tsum_congr
      intro n
      rw [Complex.real_smul, mul_pow]
      push_cast
      ring
    _ = (Real.exp (-(r : ℝ)) : ℂ) * Complex.exp ((r : ℂ) * z) := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq,
        Complex.exp_eq_exp_ℂ]
    _ = _ := by rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Unit-circle phase used at a real signed test. -/
noncomputable def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

theorem measurable_phase : Measurable phase :=
  Complex.measurable_exp.comp (Complex.measurable_ofReal.const_mul Complex.I)

theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  exact Complex.norm_exp_I_mul_ofReal t

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, mul_add, Complex.exp_add]

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_finsetSum {J : Type*} (s : Finset J) (f : J → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase_zero]
  | insert i s hi ih => simp [Finset.sum_insert hi, Finset.prod_insert hi, phase_add, ih]

variable {A : Type*} [MeasurableSpace A]

private theorem finite_tuple_phase (ν : Measure A) [IsProbabilityMeasure ν]
    (g : A → ℝ) (n : ℕ) :
    (∫ u, phase (∑ i : Fin n, g (u i)) ∂tupleLaw ν n) =
      (∫ a, phase (g a) ∂ν) ^ n := by
  unfold tupleLaw
  simp_rw [phase_finsetSum]
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin n) (μ := ν) (fun x => phase (g x)))

private theorem padded_phase_at_count (ν : Measure A) [IsProbabilityMeasure ν]
    {g : A → ℝ} (gm : Measurable g) (n : ℕ) :
    (∫ u : ℕ → A, phase (markedSum g (n,u)) ∂marksLaw ν) =
      (∫ a, phase (g a) ∂ν) ^ n := by
  have measurable : Measurable (fun x : Fin n → A => phase (∑ i : Fin n, g (x i))) :=
    measurable_phase.comp (Finset.measurable_sum _ (fun i _ => gm.comp (measurable_pi_apply i)))
  calc
    _ = ∫ u : ℕ → A, phase (∑ i : Fin n, g (prefixMarks n u i)) ∂marksLaw ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun u => congrArg phase (Fin.sum_univ_eq_sum_range _ n).symm
    _ = _ := by
      rw [← integral_map (measurable_prefixMarks n).aemeasurable measurable.aestronglyMeasurable,
        prefixMarks_law, finite_tuple_phase]

/-- The characteristic functional on the actual finite marked
Poisson sample for any real measurable mark test. -/
theorem char_sampleLaw_intensity (r : ℝ≥0) (ν : Measure A) [IsProbabilityMeasure ν]
    {g : A → ℝ} (gm : Measurable g) :
    (∫ z, phase (markedSum g z) ∂sampleLaw r ν) =
      Complex.exp ((r : ℂ) * (∫ a, phase (g a) - 1 ∂ν)) := by
  have integrablePhase : Integrable (fun a => phase (g a)) ν :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_phase.comp gm).aestronglyMeasurable (ae_of_all _ fun a => (norm_phase (g a)).le)
  have integrableSample : Integrable (fun z => phase (markedSum g z)) (sampleLaw r ν) :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_phase.comp (measurable_markedSum gm)).aestronglyMeasurable
      (ae_of_all _ fun z => (norm_phase (markedSum g z)).le)
  rw [sampleLaw] at integrableSample ⊢
  rw [integral_prod _ integrableSample, integral_sub integrablePhase (integrable_const 1)]
  have one : (∫ _ : A, (1 : ℂ) ∂ν) = 1 := by simp
  rw [one]
  simp only [padded_phase_at_count ν gm, integral_power_poisson_complex]

/-- The same characteristic law on the genuine finite observed
tuple, in terms of its actual finite intensity. -/
theorem char_intensitySample [Nonempty A] (m : Measure A) [IsFiniteMeasure m]
    {g : A → ℝ} (gm : Measurable g) :
    (∫ z, phase (observedSum g z) ∂intensitySample m) =
      Complex.exp (∫ a, phase (g a) - 1 ∂m) := by
  let rate := (m Set.univ).toNNReal
  let truncate' (z : ℕ × (ℕ → A)) : Sample A := ⟨z.1, prefixMarks z.1 z.2⟩
  have mt : Measurable truncate' := by
    apply measurable_from_prod_countable_right
    intro n
    have packed : Measurable (@Sigma.mk ℕ (fun k : ℕ => Fin k → A) n) :=
      measurable_iff_le_map.mpr (iInf_le _ n)
    exact packed.comp (measurable_prefixMarks n)
  have truncLaw : (sampleLaw rate (normalize m)).map truncate' = markedLaw rate (normalize m) :=
    truncate_law (normalize m) rate
  have eq : (observedSum g) ∘ truncate' = markedSum g := by
    funext z
    exact Fin.sum_univ_eq_sum_range (fun i => g (z.2 i)) z.1
  have meas : Measurable (fun z : Sample A => phase (observedSum g z)) :=
    measurable_phase.comp (measurable_observedSum gm)
  have norm := normalize_reconstitute m
  change (∫ z, phase (observedSum g z) ∂markedLaw rate (normalize m)) = _
  rw [← truncLaw, integral_map mt.aemeasurable meas.aestronglyMeasurable]
  change (∫ z, phase ((observedSum g ∘ truncate') z) ∂sampleLaw rate (normalize m)) = _
  rw [eq, char_sampleLaw_intensity rate (normalize m) gm]
  conv_rhs => rw [← norm, integral_smul_measure, Complex.real_smul]
  rfl

end KiwiLean.R192.FiniteMarkedCharacteristic
