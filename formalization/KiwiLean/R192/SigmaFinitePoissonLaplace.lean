import KiwiLean.R192.FiniteMarkedPoisson
import KiwiLean.R192.CountableLaplaceAssembly
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.FunProp

/-!
# R192 §1: actual countable cloud with a sigma-finite Laplace functional

Disjoint finite-mass strata index independent finite marked Poisson
samples. Null strata use a dummy mark law and have rate zero. For
each nonnegative observable whose exponential decrement is
integrable against the intensity, the countable sample satisfies
the ordinary Laplace functional. No general point-process library
or unproved Laplace schema is used.
-/

set_option autoImplicit false

open Filter MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal

namespace KiwiLean.R192.SigmaFinitePoissonLaplace

variable {E : Type*} [MeasurableSpace E]

/-- The partition underlying the countable samples. -/
noncomputable def stratum (m : Measure E) [SigmaFinite m] (n : ℕ) : Set E :=
  disjointed (spanningSets m) n

theorem measurableSet_stratum (m : Measure E) [SigmaFinite m] (n : ℕ) :
    MeasurableSet (stratum m n) :=
  MeasurableSet.disjointed (measurableSet_spanningSets m) n

theorem stratum_lt_top (m : Measure E) [SigmaFinite m] (n : ℕ) : m (stratum m n) < ∞ :=
  (measure_mono (disjointed_subset (spanningSets m) n)).trans_lt (measure_spanningSets_lt_top m n)

theorem pairwiseDisjoint_stratum (m : Measure E) [SigmaFinite m] :
    Pairwise (fun i j => Disjoint (stratum m i) (stratum m j)) :=
  disjoint_disjointed (spanningSets m)

theorem iUnion_stratum (m : Measure E) [SigmaFinite m] : ⋃ n, stratum m n = univ := by
  simp only [stratum, iUnion_disjointed, iUnion_spanningSets]

noncomputable def stratumRate (m : Measure E) [SigmaFinite m] (n : ℕ) : ℝ≥0 :=
  (m (stratum m n)).toNNReal

noncomputable def stratumLaw (m : Measure E) [SigmaFinite m] [Nonempty E] (n : ℕ) : Measure E :=
  if m (stratum m n) = 0 then Measure.dirac (Classical.arbitrary E) else cond m (stratum m n)

instance (m : Measure E) [SigmaFinite m] [Nonempty E] (n : ℕ) :
    IsProbabilityMeasure (stratumLaw m n) := by
  unfold stratumLaw
  by_cases null : m (stratum m n) = 0
  · rw [ite_eq_left null]
    infer_instance
  · rw [ite_eq_right null]
    exact cond_isProbabilityMeasure_of_finite null (stratum_lt_top m n).ne

/-- Move the finite intensity rate back inside the original
restricted-volume integral. The zero case uses its actual zero mass. -/
theorem stratumRate_mul_integral (m : Measure E) [SigmaFinite m] [Nonempty E] (n : ℕ)
    (g : E → ℝ) :
    (stratumRate m n : ℝ) * (∫ x, g x ∂stratumLaw m n) =
      ∫ x in stratum m n, g x ∂m := by
  change (m (stratum m n)).toReal * (∫ x, g x ∂stratumLaw m n) = _
  unfold stratumLaw
  by_cases null : m (stratum m n) = 0
  · have restricted : m.restrict (stratum m n) = 0 := Measure.restrict_eq_zero.mpr null
    rw [ite_eq_left null, null, ENNReal.toReal_zero, zero_mul, restricted, integral_zero_measure]
  · rw [ite_eq_right null, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    exact mul_inv_cancel_left₀ (ENNReal.toReal_pos null (stratum_lt_top m n).ne).ne' _

/-- The sample records the count and iid list of marks in every stratum. -/
abbrev Cloud (E : Type*) := ℕ → ℕ × (ℕ → E)

/-- The sample measure is an actual countable product of probability
laws, one for each independent finite stratum. -/
noncomputable def cloudLaw (m : Measure E) [SigmaFinite m] [Nonempty E] : Measure (Cloud E) :=
  Measure.infinitePi (fun n => FiniteMarkedPoisson.sampleLaw (stratumRate m n) (stratumLaw m n))

instance (m : Measure E) [SigmaFinite m] [Nonempty E] : IsProbabilityMeasure (cloudLaw m) := by
  unfold cloudLaw
  infer_instance

theorem independent_strata (m : Measure E) [SigmaFinite m] [Nonempty E] :
    iIndepFun (fun i => (fun η : Cloud E => η i)) (cloudLaw m) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
  have mapped : (fun i : ℕ => (cloudLaw m).map (fun η => η i)) =
      fun i => FiniteMarkedPoisson.sampleLaw (stratumRate m i) (stratumLaw m i) :=
    funext fun i => (measurePreserving_eval_infinitePi _ i).map_eq
  rw [mapped]
  rfl

/-- Sum the chosen marks in one stratum, before taking any limit. -/
def stratumSum (g : E → ℝ) (n : ℕ) (η : Cloud E) : ℝ :=
  FiniteMarkedPoisson.markedSum g (η n)

theorem measurable_stratumSum {g : E → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (stratumSum g n) :=
  (FiniteMarkedPoisson.measurable_markedSum hg).comp (measurable_pi_apply n)

omit [MeasurableSpace E] in
theorem stratumSum_nonneg {g : E → ℝ} (nonnegative : ∀ x, 0 ≤ g x) (n : ℕ) (η : Cloud E) :
    0 ≤ stratumSum g n η := by
  unfold stratumSum FiniteMarkedPoisson.markedSum
  exact Finset.sum_nonneg fun _ _ => nonnegative _

theorem independent_stratumSum (m : Measure E) [SigmaFinite m] [Nonempty E]
    {g : E → ℝ} (hg : Measurable g) : iIndepFun (stratumSum g) (cloudLaw m) :=
  (independent_strata m).comp (fun _ => FiniteMarkedPoisson.markedSum g)
    (fun _ => FiniteMarkedPoisson.measurable_markedSum hg)

theorem laplace_one_stratum (m : Measure E) [SigmaFinite m] [Nonempty E]
    {g : E → ℝ} (hg : Measurable g) (nonnegative : ∀ x, 0 ≤ g x) (n : ℕ) :
    (∫ η, Real.exp (-(stratumSum g n η)) ∂cloudLaw m) =
      Real.exp (-(∫ x in stratum m n, 1 - Real.exp (-(g x)) ∂m)) := by
  have marginal : MeasurePreserving (fun η : Cloud E => η n) (cloudLaw m)
      (FiniteMarkedPoisson.sampleLaw (stratumRate m n) (stratumLaw m n)) :=
    measurePreserving_eval_infinitePi _ n
  have hMeas : Measurable (fun sample : ℕ × (ℕ → E) =>
      Real.exp (-(FiniteMarkedPoisson.markedSum g sample))) :=
    Real.measurable_exp.comp (FiniteMarkedPoisson.measurable_markedSum hg).neg
  change (∫ η, Real.exp (-(FiniteMarkedPoisson.markedSum g (η n))) ∂cloudLaw m) = _
  rw [← integral_map marginal.measurable.aemeasurable hMeas.aestronglyMeasurable, marginal.map_eq,
    FiniteMarkedPoisson.laplace_sampleLaw_intensity _ _ hg nonnegative, neg_mul,
    stratumRate_mul_integral]

/-- The exact sigma-finite Laplace functional for the constructed
cloud, allowing an infinite total on exceptional samples. -/
theorem laplace_cloud (m : Measure E) [SigmaFinite m] [Nonempty E]
    {g : E → ℝ} (measurable : Measurable g) (nonnegative : ∀ x, 0 ≤ g x)
    (integrable : Integrable (fun x => 1 - Real.exp (-(g x))) m) :
    (∫ η, CountableLaplaceAssembly.expNegSum (fun n => stratumSum g n η) ∂cloudLaw m) =
      Real.exp (-(∫ x, 1 - Real.exp (-(g x)) ∂m)) := by
  let c (n : ℕ) := ∫ x in stratum m n, 1 - Real.exp (-(g x)) ∂m
  have sum : HasSum c (∫ x, 1 - Real.exp (-(g x)) ∂m) := by
    have h := hasSum_integral_iUnion (measurableSet_stratum m) (pairwiseDisjoint_stratum m)
      (f := fun x => 1 - Real.exp (-(g x)))
      (by rw [iUnion_stratum]; exact integrable.integrableOn)
    rwa [iUnion_stratum, setIntegral_univ] at h
  rw [← sum.tsum_eq]
  exact CountableLaplaceAssembly.laplace_of_independent_pieces (measurable_stratumSum measurable)
    (stratumSum_nonneg nonnegative) (independent_stratumSum m measurable) c sum.summable
    (laplace_one_stratum m measurable nonnegative)

end KiwiLean.R192.SigmaFinitePoissonLaplace
