import KiwiLean.R192.FiniteMarkedPoisson
import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# R192 §1: finite marked Poisson thinning, not just count splitting

A finite sample remembers the actual tuple of marks. For any fixed
Bernoulli subset of indices, regrouping independent marks gives
the product law on the two shorter tuples. Average first over the
independent subset and then over the pooled Poisson count.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace KiwiLean.R192.FiniteMarkedThinning

noncomputable section

open FinitePoissonSplit

/-- A random finite sample, with a dependent mark tuple of its
actual length (no padding values are observed). -/
abbrev Sample (A : Type*) := Σ n : ℕ, Fin n → A

variable {A : Type*} [MeasurableSpace A]

private theorem measurable_pack (n : ℕ) :
    Measurable (@Sigma.mk ℕ (fun k : ℕ => Fin k → A) n) :=
  measurable_iff_le_map.mpr (iInf_le _ n)

noncomputable def tupleLaw (ν : Measure A) (n : ℕ) : Measure (Fin n → A) :=
  Measure.pi (fun _ : Fin n => ν)

instance (ν : Measure A) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (tupleLaw ν n) := by unfold tupleLaw; infer_instance

noncomputable def atCount (ν : Measure A) (n : ℕ) : Measure (Sample A) :=
  (tupleLaw ν n).map (Sigma.mk n)

instance (ν : Measure A) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (atCount ν n) := by
  refine ⟨?_⟩
  rw [atCount, Measure.map_apply (measurable_pack (A := A) n) MeasurableSet.univ, preimage_univ]
  exact measure_univ

/-- Exact finite marked Poisson law, with a genuine iid tuple
conditioned on its random count. -/
noncomputable def markedLaw (r : ℝ≥0) (ν : Measure A) : Measure (Sample A) :=
  Measure.sum (fun n => poissonMeasure r {n} • atCount ν n)

private noncomputable def packFamily {J : Type*} [Fintype J] (f : J → A) : Sample A :=
  ⟨Fintype.card J, fun i => f ((Fintype.equivFin J).symm i)⟩

private theorem measurable_packFamily {J : Type*} [Fintype J] :
    Measurable (packFamily : (J → A) → Sample A) :=
  (measurable_pack (Fintype.card J)).comp (Measurable.of_eval fun i =>
    measurable_pi_apply ((Fintype.equivFin J).symm i))

private theorem map_packFamily {J : Type*} [Fintype J] (ν : Measure A) [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : J => ν)).map packFamily = atCount ν (Fintype.card J) := by
  let e := Fintype.equivFin J
  have formula : (packFamily : (J → A) → Sample A) =
      Sigma.mk (Fintype.card J) ∘ MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card J) => A) e := by
    funext x
    apply congrArg (@Sigma.mk ℕ (fun k : ℕ => Fin k → A) (Fintype.card J))
    funext i
    simpa only [e.apply_symm_apply] using (MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => A) x (e.symm i)).symm
  rw [formula, ← Measure.map_map (measurable_pack (A := A) (Fintype.card J))
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card J) => A) e).measurable,
    Measure.pi_map_piCongrLeft e (fun _ => ν)]
  rfl

/-- Regroup a fixed marked tuple by its actual coloring. The
enumerations of the two colors are determined by the subset alone. -/
noncomputable def splitTuple {n : ℕ} (s : Set (Fin n)) (f : Fin n → A) : Sample A × Sample A := by
  classical
  exact (packFamily (fun i : s => f i), packFamily (fun i : ↥sᶜ => f i))

theorem measurable_splitTuple {n : ℕ} (s : Set (Fin n)) :
    Measurable (splitTuple (A := A) s) := by
  classical
  exact (measurable_packFamily.comp (Measurable.of_eval fun i : s =>
    measurable_pi_apply i.val)).prodMk
      (measurable_packFamily.comp (Measurable.of_eval fun i : ↥sᶜ =>
        measurable_pi_apply i.val))

/-- This is the conditional law of all marks given a fixed color
pattern, not only the law of the two lengths. -/
theorem splitTuple_law (ν : Measure A) [IsProbabilityMeasure ν] {n : ℕ} (s : Set (Fin n)) :
    (tupleLaw ν n).map (splitTuple s) = (atCount ν s.ncard).prod (atCount ν (n - s.ncard)) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => A) (· ∈ s)
  have eq : splitTuple (A := A) s = Prod.map packFamily packFamily ∘ e := by
    funext f
    rfl
  have left : Fintype.card s = s.ncard := (Nat.card_eq_fintype_card (α := s)).symm.trans (Nat.card_coe_set_eq s)
  have right : Fintype.card ↥sᶜ = n - s.ncard := by
    have eq := @Fintype.card_subtype_compl (Fin n) inferInstance (fun i => i ∈ s)
      (inferInstanceAs (Fintype s)) (inferInstanceAs (Fintype ↥sᶜ))
    exact eq.trans (by rw [Fintype.card_fin, left])
  have mp := (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => ν) (· ∈ s)).map_eq
  change (tupleLaw ν n).map e = (Measure.pi (fun _ : s => ν)).prod (Measure.pi (fun _ : ↥sᶜ => ν)) at mp
  rw [eq, ← Measure.map_map (measurable_packFamily.prodMap measurable_packFamily) e.measurable,
    mp, ← Measure.map_prod_map _ _ measurable_packFamily measurable_packFamily]
  change ((Measure.pi (fun _ : s => ν)).map packFamily).prod
    ((Measure.pi (fun _ : ↥sᶜ => ν)).map packFamily) = _
  rw [map_packFamily (J := s) ν, map_packFamily (J := ↥sᶜ) ν, left, right]

/-- Conditional on `n`, sample an actual independent Bernoulli
subset and an independent iid marked tuple before regrouping. -/
noncomputable def splitGivenCount (ν : Measure A) (n : ℕ) (p : I) : Measure (Sample A × Sample A) :=
  ((setBernoulli (Set.univ : Set (Fin n)) p).prod (tupleLaw ν n)).map
    (fun z => splitTuple z.1 z.2)

private theorem subsetCard_law (n : ℕ) (p : I) :
    (setBernoulli (Set.univ : Set (Fin n)) p).map Set.ncard = binomial n p := by
  apply Measure.ext_iff_singleton.mpr
  intro k
  rw [map_ncard_setBernoulli_singleton (finite_univ : (Set.univ : Set (Fin n)).Finite),
    binomial_singleton, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem subsetSize_law (n : ℕ) (p : I) :
    (setBernoulli (Set.univ : Set (Fin n)) p).map (fun s => (s.ncard, n - s.ncard)) =
      conditionalSplit n p := by
  rw [conditionalSplit, ← subsetCard_law n p,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

theorem splitGivenCount_apply (ν : Measure A) [IsProbabilityMeasure ν] (n : ℕ) (p : I)
    {U : Set (Sample A × Sample A)} (hU : MeasurableSet U) :
    splitGivenCount ν n p U =
      ∫⁻ z, (atCount ν z.1).prod (atCount ν z.2) U ∂conditionalSplit n p := by
  let f : Set (Fin n) × (Fin n → A) → Sample A × Sample A := fun z => splitTuple z.1 z.2
  have fm : Measurable f := measurable_from_prod_countable_right (fun s => measurable_splitTuple s)
  have fiber (s : Set (Fin n)) :
      tupleLaw ν n (Prod.mk s ⁻¹' (f ⁻¹' U)) =
        (atCount ν s.ncard).prod (atCount ν (n - s.ncard)) U := by
    change tupleLaw ν n (splitTuple s ⁻¹' U) = _
    rw [← Measure.map_apply (measurable_splitTuple s) hU, splitTuple_law ν s]
  have am : Measurable (fun z : ℕ × ℕ => (atCount ν z.1).prod (atCount ν z.2) U) :=
    measurable_of_countable _
  have nm : Measurable (fun s : Set (Fin n) => (s.ncard, n - s.ncard)) := measurable_of_countable _
  rw [splitGivenCount, Measure.map_apply fm hU, Measure.prod_apply (fm hU),
    ← subsetSize_law, lintegral_map am nm]
  exact lintegral_congr fiber

/-- The actual finite Poisson sample, colored independently
conditional on its size, and then separated into two samples. -/
noncomputable def splitMarkedLaw (ν : Measure A) (r : ℝ≥0) (p : I) : Measure (Sample A × Sample A) :=
  Measure.sum (fun n => poissonMeasure r {n} • splitGivenCount ν n p)

theorem splitMarkedLaw_eq_product (ν : Measure A) [IsProbabilityMeasure ν] (r : ℝ≥0) (p : I) :
    splitMarkedLaw ν r p = (markedLaw (firstRate r p) ν).prod (markedLaw (secondRate r p) ν) := by
  ext U hU
  let G (z : ℕ × ℕ) := (atCount ν z.1).prod (atCount ν z.2) U
  have calcSplit : splitMarkedLaw ν r p U = ∫⁻ z, G z ∂splitCounts r p := by
    rw [splitMarkedLaw, splitCounts, Measure.sum_apply _ hU, lintegral_sum_measure]
    apply tsum_congr
    intro n
    rw [Measure.smul_apply, lintegral_smul_measure, splitGivenCount_apply ν n p hU]
  rw [calcSplit, splitCounts_eq_independent_poisson, lintegral_countable',
    markedLaw, markedLaw, Measure.prod_sum, Measure.sum_apply _ hU]
  apply tsum_congr
  intro z
  have single : ({z} : Set (ℕ × ℕ)) = ({z.1} : Set ℕ) ×ˢ {z.2} := by
    ext y
    simp [Prod.ext_iff]
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply, Measure.smul_apply,
    single, Measure.prod_prod]
  simp only [G, smul_eq_mul, mul_assoc, mul_comm]

end

end KiwiLean.R192.FiniteMarkedThinning
