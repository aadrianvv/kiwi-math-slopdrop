import KiwiLean.R192.PaddedMarkedThinning
import KiwiLean.R192.SigmaFinitePoissonLaplace

/-!
# R192 §1: countable marked-cloud thinning

The product of countable independent rows commutes with splitting
each row into two independent columns. We verify this on finite
square cylinders and then apply it twice to the actual cloud.
The input label field is independent of the entire pooled cloud.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace KiwiLean.R192.CountableMarkedThinning

open FinitePoissonSplit FiniteMarkedPoisson FiniteMarkedThinning PaddedMarkedThinning
  SigmaFinitePoissonLaplace

private def squareSpanning {ι A : Type*} [MeasurableSpace A]
    (P : Measure (ι → A)) [IsFiniteMeasure P] :
    P.FiniteSpanningSetsIn (squareCylinders (fun _ : ι => {s : Set A | MeasurableSet s})) where
  set := fun _ => Set.univ
  set_mem := fun _ => ⟨∅, fun _ => Set.univ, by simp, by simp⟩
  finite := fun _ => measure_lt_top _ _
  spanning := by
    ext x
    exact ⟨fun _ => Set.mem_univ x, fun _ => Set.mem_iUnion.mpr ⟨0, Set.mem_univ x⟩⟩

/-- The coordinatewise unzip of the countable product of product
measures is exactly the product of the two countable measures. -/
theorem infinitePi_unzip {ι A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ι → Measure A) (ν : ι → Measure B)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi (fun i => (μ i).prod (ν i))).map
      (MeasurableEquiv.arrowProdEquivProdArrow A B ι) =
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  classical
  symm
  refine Measure.prod_eq_generateFrom generateFrom_squareCylinders generateFrom_squareCylinders
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (fun _ => MeasurableSet.univ))
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (fun _ => MeasurableSet.univ))
    (squareSpanning (Measure.infinitePi μ)) (squareSpanning (Measure.infinitePi ν)) ?_
  rintro S ⟨s, a, ma, rfl⟩ T ⟨t, b, mb, rfl⟩
  have am (i : ι) : MeasurableSet (a i) := ma i (Set.mem_univ i)
  have bm (i : ι) : MeasurableSet (b i) := mb i (Set.mem_univ i)
  let a' (i : ι) := if i ∈ s then a i else Set.univ
  let b' (i : ι) := if i ∈ t then b i else Set.univ
  have am' (i : ι) : MeasurableSet (a' i) := by unfold a'; split_ifs <;> simp [am]
  have bm' (i : ι) : MeasurableSet (b' i) := by unfold b'; split_ifs <;> simp [bm]
  let e := MeasurableEquiv.arrowProdEquivProdArrow A B ι
  have preimage : e ⁻¹' ((s : Set ι).pi a ×ˢ (t : Set ι).pi b) =
      ((s ∪ t : Finset ι) : Set ι).pi (fun i => a' i ×ˢ b' i) := by
    ext x
    change ((∀ i ∈ (s : Set ι), (x i).1 ∈ a i) ∧ (∀ i ∈ (t : Set ι), (x i).2 ∈ b i)) ↔
      (∀ i ∈ ((s ∪ t : Finset ι) : Set ι), (x i).1 ∈ a' i ∧ (x i).2 ∈ b' i)
    constructor
    · intro h i _
      refine ⟨?_, ?_⟩
      · by_cases hs : i ∈ s
        · simpa only [a', ite_eq_left hs] using h.1 i hs
        · simp [a', hs]
      · by_cases ht : i ∈ t
        · simpa only [b', ite_eq_left ht] using h.2 i ht
        · simp [b', ht]
    · intro h
      refine ⟨?_, ?_⟩
      · intro i hi
        have hi' : i ∈ s := hi
        simpa only [a', ite_eq_left hi'] using (h i (Finset.mem_union_left t hi')).1
      · intro i hi
        have hi' : i ∈ t := hi
        simpa only [b', ite_eq_left hi'] using (h i (Finset.mem_union_right s hi')).2
  change (Measure.infinitePi (fun i => (μ i).prod (ν i))).map e
    ((s : Set ι).pi a ×ˢ (t : Set ι).pi b) = _
  rw [Measure.map_apply e.measurable
      ((MeasurableSet.pi s.countable_toSet (fun i _ => am i)).prod
        (MeasurableSet.pi t.countable_toSet (fun i _ => bm i))), preimage,
    Measure.infinitePi_pi _ (fun i _ => (am' i).prod (bm' i)),
    Measure.infinitePi_pi _ (fun i _ => am i), Measure.infinitePi_pi _ (fun i _ => bm i)]
  simp_rw [Measure.prod_prod, Finset.prod_mul_distrib]
  have ap : (∏ i ∈ s ∪ t, μ i (a' i)) = ∏ i ∈ s, μ i (a i) := by
    rw [← Finset.prod_subset (Finset.subset_union_left (s₂ := t))
      (fun i _ hi => by simp [a', hi])]
    exact Finset.prod_congr rfl (fun i hi => by simp [a', hi])
  have bp : (∏ i ∈ s ∪ t, ν i (b' i)) = ∏ i ∈ t, ν i (b i) := by
    rw [← Finset.prod_subset (Finset.subset_union_right (s₁ := s))
      (fun i _ hi => by simp [b', hi])]
    exact Finset.prod_congr rfl (fun i hi => by simp [b', hi])
  rw [ap, bp]

theorem infinitePi_zip {ι A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ι → Measure A) (ν : ι → Measure B)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
      (MeasurableEquiv.arrowProdEquivProdArrow A B ι).symm =
      Measure.infinitePi (fun i => (μ i).prod (ν i)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow A B ι
  change ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map e.symm = _
  rw [← infinitePi_unzip μ ν, Measure.map_map e.symm.measurable e.measurable]
  simp only [MeasurableEquiv.symm_comp_self, Measure.map_id]

variable {A : Type*} [MeasurableSpace A]

instance (ν : Measure A) [IsProbabilityMeasure ν] (r : ℝ≥0) :
    IsProbabilityMeasure (markedLaw r ν) := by
  refine ⟨?_⟩
  rw [markedLaw, Measure.sum_apply _ MeasurableSet.univ]
  have eq := congrArg (fun m : Measure ℕ => m Set.univ) (Measure.sum_smul_dirac (poissonMeasure r))
  rw [Measure.sum_apply _ MeasurableSet.univ] at eq
  simpa only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] using eq

/-- Label the original independent cloud rows and return the two
arrays of their complete non-padded marked samples. -/
noncomputable def splitCloud
    (z : Cloud A × (ℕ → Set ℕ)) : (ℕ → Sample A) × (ℕ → Sample A) :=
  ((fun n => (splitPadded (z.1 n, z.2 n)).1), fun n => (splitPadded (z.1 n, z.2 n)).2)

theorem splitCloud_law (r : ℕ → ℝ≥0) (ν : ℕ → Measure A)
    [∀ n, IsProbabilityMeasure (ν n)] (p : I) :
    ((Measure.infinitePi (fun n => sampleLaw (r n) (ν n))).prod
        (Measure.infinitePi (fun _ : ℕ => labelsLaw p))).map splitCloud =
      (Measure.infinitePi (fun n => markedLaw (firstRate (r n) p) (ν n))).prod
        (Measure.infinitePi (fun n => markedLaw (secondRate (r n) p) (ν n))) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow (ℕ × (ℕ → A)) (Set ℕ) ℕ
  let d := MeasurableEquiv.arrowProdEquivProdArrow (Sample A) (Sample A) ℕ
  let f (x : ℕ → (ℕ × (ℕ → A)) × Set ℕ) (n : ℕ) := splitPadded (x n)
  have fm : Measurable f := Measurable.of_eval (fun n => measurable_splitPadded.comp (measurable_pi_apply n))
  have eq : splitCloud (A := A) = d ∘ f ∘ e.symm := rfl
  rw [eq, ← Measure.map_map d.measurable (fm.comp e.symm.measurable),
    ← Measure.map_map fm e.symm.measurable, infinitePi_zip]
  change ((Measure.infinitePi (fun n => (sampleLaw (r n) (ν n)).prod (labelsLaw p))).map
    (fun x n => splitPadded (x n))).map d = _
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_splitPadded)]
  simp_rw [splitPadded_law]
  exact infinitePi_unzip _ _

/-- Countable thinning for the actual sigma-finite cloud:
given the original pooled count/list array, external independent
Bernoulli labels select two independently distributed marked
arrays, with the stated intensity factors on every stratum. -/
theorem split_sigma_finite_cloud [Nonempty A] (m : Measure A) [SigmaFinite m] (p : I) :
    ((cloudLaw m).prod (Measure.infinitePi (fun _ : ℕ => labelsLaw p))).map splitCloud =
      (Measure.infinitePi (fun n => markedLaw (firstRate (stratumRate m n) p) (stratumLaw m n))).prod
        (Measure.infinitePi (fun n => markedLaw (secondRate (stratumRate m n) p) (stratumLaw m n))) := by
  exact splitCloud_law (stratumRate m) (stratumLaw m) p

end KiwiLean.R192.CountableMarkedThinning
