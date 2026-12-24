import KiwiLean.R192.FiniteMarkedThinning

/-!
# R192 §1: coloring the actual Poisson-count/list sample

Take the exact count/list law used by the stable cloud and an
independent infinite Bernoulli field. Restrict both lists to the
random finite count. The two fully marked outputs have the product
law already proved for finite tuples.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace KiwiLean.R192.PaddedMarkedThinning

open FinitePoissonSplit FiniteMarkedPoisson FiniteMarkedThinning

variable {A : Type*} [MeasurableSpace A]

/-- Independent labels on every padded index, whether eventually
observed or not. -/
noncomputable def labelsLaw (p : I) : Measure (Set ℕ) :=
  setBernoulli Set.univ p

instance (p : I) : IsProbabilityMeasure (labelsLaw p) := by unfold labelsLaw; infer_instance

def prefixMarks (n : ℕ) (f : ℕ → A) (i : Fin n) : A := f i

def prefixColors (n : ℕ) (s : Set ℕ) : Set (Fin n) := Fin.val ⁻¹' s

theorem measurable_prefixMarks (n : ℕ) : Measurable (prefixMarks (A := A) n) :=
  Measurable.of_eval (fun i : Fin n => measurable_pi_apply (i : ℕ))

theorem measurable_prefixColors (n : ℕ) : Measurable (prefixColors n) := by
  exact MeasurableEquiv.setOfPred.measurable.comp
    (Measurable.of_eval (fun i : Fin n =>
      (measurable_pi_apply (i : ℕ)).comp MeasurableEquiv.setOfPred.symm.measurable))

theorem prefixMarks_law (ν : Measure A) [IsProbabilityMeasure ν] (n : ℕ) :
    (marksLaw ν).map (prefixMarks n) = tupleLaw ν n := by
  unfold marksLaw tupleLaw
  change (Measure.infinitePi (fun _ : ℕ => ν)).map (fun f (i : Fin n) => f i) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

theorem prefixColors_law (p : I) (n : ℕ) :
    (labelsLaw p).map (prefixColors n) = setBernoulli (Set.univ : Set (Fin n)) p := by
  unfold labelsLaw
  let f : (ℕ → Prop) → (Fin n → Prop) := fun h i => h i
  have fm : Measurable f := Measurable.of_eval (fun i : Fin n => measurable_pi_apply (i : ℕ))
  have eq : (prefixColors n) ∘ (fun h : ℕ → Prop => {i | h i}) =
      (fun h : Fin n → Prop => {i | h i}) ∘ f := rfl
  have mkN : Measurable (fun h : ℕ → Prop => {i | h i}) := MeasurableEquiv.setOfPred.measurable
  have mkFin : Measurable (fun h : Fin n → Prop => {i | h i}) := MeasurableEquiv.setOfPred.measurable
  rw [setBernoulli_eq_map, setBernoulli_eq_map,
    Measure.map_map (measurable_prefixColors n) mkN, eq, ← Measure.map_map mkFin fm]
  change ((Measure.infinitePi (fun _ : ℕ => bernoulliMeasure True False p)).map
      (fun h (i : Fin n) => h i)).map _ = _
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]
  rfl

noncomputable def splitFixed (n : ℕ) (v : (ℕ → A) × Set ℕ) : Sample A × Sample A :=
  splitTuple (prefixColors n v.2) (prefixMarks n v.1)

theorem measurable_splitFixed (n : ℕ) : Measurable (splitFixed (A := A) n) := by
  let f : Set (Fin n) × (Fin n → A) → Sample A × Sample A := fun z => splitTuple z.1 z.2
  have fm : Measurable f := measurable_from_prod_countable_right (fun s => measurable_splitTuple s)
  exact fm.comp (((measurable_prefixColors n).comp measurable_snd).prodMk
    ((measurable_prefixMarks n).comp measurable_fst))

theorem splitFixed_law (ν : Measure A) [IsProbabilityMeasure ν] (p : I) (n : ℕ) :
    ((marksLaw ν).prod (labelsLaw p)).map (splitFixed n) = splitGivenCount ν n p := by
  let f : Set (Fin n) × (Fin n → A) → Sample A × Sample A := fun z => splitTuple z.1 z.2
  have fm : Measurable f := measurable_from_prod_countable_right (fun s => measurable_splitTuple s)
  have eq : splitFixed (A := A) n = f ∘
      Prod.map (prefixColors n) (prefixMarks n) ∘ Prod.swap := rfl
  have swapMeas : Measurable (@Prod.swap (ℕ → A) (Set ℕ)) :=
    measurable_snd.prodMk measurable_fst
  have gMeas : Measurable (Prod.map (prefixColors n) (prefixMarks (A := A) n)) :=
    (measurable_prefixColors n).prodMap (measurable_prefixMarks n)
  rw [eq, ← Measure.map_map fm (gMeas.comp swapMeas),
    ← Measure.map_map gMeas swapMeas, Measure.prod_swap,
    ← Measure.map_prod_map _ _ (measurable_prefixColors n) (measurable_prefixMarks n),
    prefixColors_law, prefixMarks_law]
  rfl

/-- Label the real padded sample and keep each color as a genuine
finite (count, tuple) sample. -/
noncomputable def splitPadded (z : (ℕ × (ℕ → A)) × Set ℕ) : Sample A × Sample A :=
  splitFixed z.1.1 (z.1.2, z.2)

theorem measurable_splitPadded : Measurable (splitPadded (A := A)) := by
  let f : ℕ × ((ℕ → A) × Set ℕ) → Sample A × Sample A := fun z => splitFixed z.1 z.2
  have fm : Measurable f := measurable_from_prod_countable_right (fun n => measurable_splitFixed n)
  exact fm.comp MeasurableEquiv.prodAssoc.measurable

/-- The exact two independent marked laws obtained from the very
same count/list sampler used for the stable matrix. The labels
are external independent Bernoulli choices, not mere count draws. -/
theorem splitPadded_law (ν : Measure A) [IsProbabilityMeasure ν] (r : ℝ≥0) (p : I) :
    ((sampleLaw r ν).prod (labelsLaw p)).map splitPadded =
      (markedLaw (firstRate r p) ν).prod (markedLaw (secondRate r p) ν) := by
  let f : ℕ × ((ℕ → A) × Set ℕ) → Sample A × Sample A := fun z => splitFixed z.1 z.2
  have fm : Measurable f := measurable_from_prod_countable_right (fun n => measurable_splitFixed n)
  have eq : splitPadded (A := A) = f ∘ MeasurableEquiv.prodAssoc := rfl
  rw [eq, ← Measure.map_map fm MeasurableEquiv.prodAssoc.measurable, sampleLaw,
    Measure.prodAssoc_prod, ← splitMarkedLaw_eq_product]
  ext U hU
  rw [Measure.map_apply fm hU, Measure.prod_apply (fm hU), lintegral_countable',
    splitMarkedLaw, Measure.sum_apply _ hU]
  apply tsum_congr
  intro n
  change ((marksLaw ν).prod (labelsLaw p)) ((splitFixed n) ⁻¹' U) * poissonMeasure r {n} =
    (poissonMeasure r {n} • splitGivenCount ν n p) U
  rw [← Measure.map_apply (measurable_splitFixed n) hU, splitFixed_law, Measure.smul_apply,
    smul_eq_mul, mul_comm]

end KiwiLean.R192.PaddedMarkedThinning
