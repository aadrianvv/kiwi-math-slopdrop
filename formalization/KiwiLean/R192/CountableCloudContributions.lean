module

public import KiwiLean.R192.BernoulliProductSplit

@[expose] public section

/-!
# R192 §2: retain each atom's centered contribution

Linearity in the marked slot extends from finite clouds to the
actual series. A term is bounded by its response with identities
in the other slots, and those bounds sum to one. This justifies
summing the centered expectations without discarding any positive
contribution. Unlike a bare limit of strict finite inequalities,
the proof keeps a designated strict term in the limiting gap.
-/

namespace KiwiLean.R192.CountableCloudContributions

open MeasureTheory ProbabilityTheory Matrix Set Classical
open R192.ResolventMonotonicity R192.MixedDiscriminantNormalized
open R192.MixedDiscriminantIntegral R192.MatrixBernoulliReweight
open R192.CountableCloudSeries R192.FiniteCloudReplacement
open R192.CountableCloudReplacement R192.BernoulliProductSplit
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator unitInterval

noncomputable section
variable {n : ℕ} {ι : Type*}

theorem coloredProp_hasSum {V : ι → Mat n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n)) (η : ι → Prop) :
    HasSum (fun j => bitValue (η j) • V j) (coloredProp V η) := by
  simpa only [bitValue_eq_indicator, coloredProp] using colored_hasSum hV total (fun j => toBit (η j))

theorem coloredProp_mem_interval {V : ι → Mat n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n)) (η : ι → Prop) :
    coloredProp V η ∈ Icc (0 : Mat n) 1 :=
  colored_mem_interval hV total (fun j => toBit (η j))

/-- Changing exactly one color from False to True adds precisely
that atom to the actual countable sum. -/
theorem coloredProp_add_one {V : ι → Mat n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n)) {i : ι} {η₀ η₁ : ι → Prop}
    (initial : ¬ η₀ i) (final : η₁ i) (same : ∀ j ≠ i, η₀ j = η₁ j) :
    coloredProp V η₁ = coloredProp V η₀ + V i := by
  have h := (coloredProp_hasSum hV total η₀).add (hasSum_ite_eq i (V i))
  have terms : (fun j => bitValue (η₀ j) • V j + if j = i then V i else 0) =
      (fun j => bitValue (η₁ j) • V j) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [bitValue, initial, final]
    · simp [hj, same j hj]
  rw [terms] at h
  exact (coloredProp_hasSum hV total η₁).tsum_eq.symm.trans h.tsum_eq

theorem coloredProp_splice_true {V : ι → Mat n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n))
    (i : ι) (o : Rest i → Prop) :
    coloredProp V (splice i o True) = coloredProp V (splice i o False) + V i := by
  apply coloredProp_add_one hV total (i := i)
  · simp
  · simp
  · exact fun j hj => by simp [hj]

theorem atom_mem_interval {V : ι → Mat n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n)) (j : ι) :
    V j ∈ Icc (0 : Mat n) 1 := by
  refine ⟨hV j, ?_⟩
  simpa only [Finset.sum_singleton] using sum_le_hasSum ({j} : Finset ι) (fun i _ => hV i) total

/-- The fixed-slot response is literally a continuous linear
map of the original normalized polarization in that slot. -/
def slotFunctional (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ)
    (X : Mat n) : Mat n →L[ℝ] ℝ :=
  (mixedContinuous n).toContinuousLinearMap (testSlots k 0 active r X) k

@[simp] theorem slotFunctional_apply (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ)
    (X W : Mat n) : slotFunctional k active r X W = response k active r W X := by
  change mixed (Function.update (testSlots k 0 active r X) k W) = _
  unfold response
  congr 1
  funext j
  by_cases hj : j = k
  · subst j
    simp [testSlots]
  · simp [testSlots, hj]

theorem response_all_identity {k : Fin n} {active : Finset (Fin n)} {r : Fin n → ℝ}
    (positive : ∀ j ∈ active, 0 < r j) :
    response k active r (1 : Mat n) 1 = 1 := by
  have eq : testSlots k (1 : Mat n) active r 1 = fun _ => 1 := by
    funext j
    by_cases hj : j = k
    · simp [testSlots, hj]
    · by_cases hactive : j ∈ active
      · simp [testSlots, hj, hactive, reweight_one (positive j hactive)]
      · simp [testSlots, hj, hactive]
  rw [response, eq, mixed_const, Matrix.det_one]

/-- The summable domination is exactly the original
all-other-slots-identity budget, of total mass one. -/
theorem all_identity_budget {k : Fin n} {active : Finset (Fin n)} {r : Fin n → ℝ}
    (positive : ∀ j ∈ active, 0 < r j) {V : ι → Mat n} (total : HasSum V (1 : Mat n)) :
    HasSum (fun j => response k active r (V j) 1) (1 : ℝ) := by
  simpa only [slotFunctional_apply, response_all_identity positive] using
    (slotFunctional k active r 1).hasSum total

def atomTest (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ)
    (V : ι → Mat n) (i : ι) (η : ι → Prop) : ℝ :=
  response k active r (V i) (coloredProp V η)

theorem measurable_atomTest [Countable ι] (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ)
    (V : ι → Mat n) (j : ι) : Measurable (atomTest k active r V j) :=
  measurable_response (k := k) (active := active) (r := r)
    measurable_const (measurable_coloredProp (fun _ => measurable_const) measurable_id)

theorem atomTest_mem_unit {k : Fin n} {active : Finset (Fin n)} {r : Fin n → ℝ}
    (positive : ∀ j ∈ active, 0 < r j) {V : ι → Mat n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n)) (j : ι) (η : ι → Prop) :
    atomTest k active r V j η ∈ Icc (0 : ℝ) 1 :=
  response_mem_unit (k := k) positive (atom_mem_interval hV total j) (coloredProp_mem_interval hV total η)

def atomGap (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ)
    (V : ι → Mat n) (i : ι) (o : Rest i → Prop) : ℝ :=
  atomTest k active r V i (splice i o True) - atomTest k active r V i (splice i o False)

theorem measurable_atomGap [Countable ι] (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ)
    (V : ι → Mat n) (i : ι) : Measurable (atomGap k active r V i) :=
  ((measurable_atomTest k active r V i).comp (measurable_splice i True)).sub
    ((measurable_atomTest k active r V i).comp (measurable_splice i False))

theorem atomGap_nonneg {k : Fin n} {active : Finset (Fin n)} {r : Fin n → ℝ}
    (positive : ∀ j ∈ active, 0 < r j) {V : ι → Mat n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n)) (i : ι) (o : Rest i → Prop) :
    0 ≤ atomGap k active r V i o := by
  apply sub_nonneg.mpr
  exact test_mixed_mono (k := k) (hV i) positive
    (coloredProp_mem_interval hV total (splice i o False)).1
    (by rw [coloredProp_splice_true hV total]; exact le_add_of_nonneg_right (hV i))
    (coloredProp_mem_interval hV total (splice i o True)).2

theorem integrable_atomGap [Countable ι] {k : Fin n} {active : Finset (Fin n)} {r : Fin n → ℝ}
    (positive : ∀ j ∈ active, 0 < r j) (p : I) {V : ι → Mat n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n)) (i : ι) :
    Integrable (atomGap k active r V i) (propColorLaw (Rest i) p) := by
  apply Integrable.of_mem_Icc 0 1 (measurable_atomGap k active r V i).aemeasurable
  apply ae_of_all
  intro o
  refine ⟨atomGap_nonneg positive hV total i o, ?_⟩
  exact (sub_le_self _ (atomTest_mem_unit (k := k) positive hV total i (splice i o False)).1).trans
    (atomTest_mem_unit (k := k) positive hV total i (splice i o True)).2

def centeredAtom (p : I) (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ)
    (V : ι → Mat n) (i : ι) (η : ι → Prop) : ℝ :=
  (bitValue (η i) - (p : ℝ)) * atomTest k active r V i η

theorem centeredAtom_integral [Countable ι] {k : Fin n} {active : Finset (Fin n)} {r : Fin n → ℝ}
    (positive : ∀ j ∈ active, 0 < r j) (p : I) {V : ι → Mat n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n)) (i : ι) :
    (∫ η, centeredAtom p k active r V i η ∂propColorLaw ι p) =
      (p : ℝ) * (1 - (p : ℝ)) * (∫ o, atomGap k active r V i o ∂propColorLaw (Rest i) p) :=
  integral_centered_at i p (measurable_atomTest k active r V i)
    (atomTest_mem_unit (k := k) positive hV total i)

theorem centeredAtom_expectation_nonneg [Countable ι] {k : Fin n}
    {active : Finset (Fin n)} {r : Fin n → ℝ}
    (positive : ∀ j ∈ active, 0 < r j) (p : I) {V : ι → Mat n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n)) (i : ι) :
    0 ≤ ∫ η, centeredAtom p k active r V i η ∂propColorLaw ι p := by
  rw [centeredAtom_integral positive p hV total i]
  exact mul_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2))
    (integral_nonneg (atomGap_nonneg positive hV total i))

private theorem centeredAtom_hasSum {k : Fin n} {active : Finset (Fin n)} {r : Fin n → ℝ}
    (p : I) {V : ι → Mat n} (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n))
    (η : ι → Prop) :
    HasSum (fun j => centeredAtom p k active r V j η)
      (response k active r (coloredProp V η) (coloredProp V η) -
        (p : ℝ) * response k active r 1 (coloredProp V η)) := by
  let L := slotFunctional k active r (coloredProp V η)
  have constant := L.hasSum total
  have selected := L.hasSum (coloredProp_hasSum hV total η)
  have difference := selected.sub (constant.mul_left (p : ℝ))
  have summands : (fun j => L (bitValue (η j) • V j) - (p : ℝ) * L (V j)) =
      (fun j => centeredAtom p k active r V j η) := by
    funext j
    simp only [L, map_smul, smul_eq_mul, slotFunctional_apply, centeredAtom, atomTest]
    ring
  rw [summands] at difference
  simpa only [L, slotFunctional_apply] using difference

/-- The exact expected total gap is the sum of all the centered
individual contributions. In particular a positive individual
term cannot disappear in the countable limit. -/
theorem expected_gap_hasSum [Countable ι] {k : Fin n} {active : Finset (Fin n)} {r : Fin n → ℝ}
    (positive : ∀ j ∈ active, 0 < r j) (p : I) {V : ι → Mat n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n)) :
    HasSum (fun j => ∫ η, centeredAtom p k active r V j η ∂propColorLaw ι p)
      ((∫ η, response k active r (coloredProp V η) (coloredProp V η) ∂propColorLaw ι p) -
        (p : ℝ) * (∫ η, response k active r 1 (coloredProp V η) ∂propColorLaw ι p)) := by
  let μ := propColorLaw ι p
  let B := coloredProp V
  let H := atomTest k active r V
  let G := centeredAtom p k active r V
  let bound j := response k active r (V j) 1
  have mB : Measurable B := measurable_coloredProp (fun _ => measurable_const) measurable_id
  have hb η : B η ∈ Icc (0 : Mat n) 1 := coloredProp_mem_interval hV total η
  have identity : (1 : Mat n) ∈ Icc (0 : Mat n) 1 :=
    ⟨(Matrix.PosDef.one : (1 : Mat n).PosDef).posSemidef.nonneg, le_rfl⟩
  let left η := response k active r 1 (B η)
  let right η := response k active r (B η) (B η)
  have leftInt : Integrable left μ :=
    integrable_response positive measurable_const mB (fun _ => identity) hb
  have rightInt : Integrable right μ := integrable_response positive mB mB hb hb
  have mG (j : ι) : Measurable (G j) :=
    (((measurable_of_countable bitValue).comp (measurable_pi_apply j)).sub measurable_const).mul
      (measurable_atomTest k active r V j)
  have dom (j : ι) (η : ι → Prop) : ‖G j η‖ ≤ bound j := by
    have Hunit := atomTest_mem_unit (k := k) positive hV total j η
    have hmono : H j η ≤ bound j :=
      test_mixed_mono (k := k) (hV j) positive (hb η).1 (hb η).2 le_rfl
    change ‖(bitValue (η j) - (p : ℝ)) * H j η‖ ≤ bound j
    rw [norm_mul, Real.norm_of_nonneg Hunit.1]
    calc
      _ ≤ 1 * H j η := mul_le_mul_of_nonneg_right (bitValue_centered_norm_le_one p (η j)) Hunit.1
      _ ≤ bound j := by simpa only [one_mul] using hmono
  have hsum : HasSum (fun j => ∫ η, G j η ∂μ) (∫ η, right η - (p : ℝ) * left η ∂μ) :=
    hasSum_integral_of_dominated_convergence (fun j _ => bound j)
      (fun j => (mG j).aestronglyMeasurable) (fun j => ae_of_all μ (dom j))
      (ae_of_all μ (fun _ => (all_identity_budget (k := k) positive total).summable))
      (integrable_const (∑' j, bound j))
      (ae_of_all μ (centeredAtom_hasSum (k := k) (active := active) (r := r) p hV total))
  rw [integral_sub rightInt (leftInt.const_mul (p : ℝ)), integral_const_mul] at hsum
  exact hsum

end
end KiwiLean.R192.CountableCloudContributions
