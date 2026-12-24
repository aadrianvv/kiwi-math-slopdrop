module

public import KiwiLean.R192.CountableCloudContributions
public import KiwiLean.R192.RankOneReweightStrictness
public import KiwiLean.R192.StrictGeometricPair

@[expose] public section

/-!
# R192 §2: a witnessed pair makes the countable replacement strict

At the selected first atom, freeze the second selected color and
all other colors. The deterministic rank-one resolvent theorem
is strict whenever the marked direction is not an eigenvector.
Toggling the other selected atom guarantees that one of the two
configurations has this property. The two genuine Bernoulli
probabilities are positive, so a strictly positive centered
contribution survives in the summed expectation.
-/

namespace KiwiLean.R192.StrictCountableReplacement

open MeasureTheory ProbabilityTheory Matrix Set Classical
open R192.ResolventMonotonicity R192.MixedDiscriminantNormalized
open R192.MatrixBernoulliReweight R192.RankOneReweightStrictness R192.StrictGeometricPair
open R192.CountableCloudSeries R192.CountableCloudReplacement
open R192.BernoulliProductSplit R192.CountableCloudContributions
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator unitInterval

noncomputable section
variable {n : ℕ} {ι : Type*}

/-- It is enough that the two witnessed atoms are rank one.
Other terms may be arbitrary PSD matrices, including padded zeros. -/
def HasWitness (V : ι → Mat n) : Prop :=
  ∃ (i j : ι) (v w : Fin n → ℝ), i ≠ j ∧
    V i = vecMulVec v v ∧ V j = vecMulVec w w ∧
      (∀ t : ℝ, w ≠ t • v) ∧ v ⬝ᵥ w ≠ 0

private theorem frozen_subseries_add_other {V : ι → Mat n}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n)) {i j : ι} (different : j ≠ i)
    (o : Rest (⟨j,different⟩ : Rest i) → Prop) :
    coloredProp V (splice i (splice (⟨j,different⟩ : Rest i) o True) False) =
    coloredProp V (splice i (splice (⟨j,different⟩ : Rest i) o False) False) + V j := by
  apply coloredProp_add_one hV total (i := j)
  · simp [different]
  · simp [different]
  · intro l hlj
    by_cases hli : l = i
    · subst l
      simp only [splice_self]
    · have hk : (⟨l,hli⟩ : Rest i) ≠ (⟨j,different⟩ : Rest i) := fun h => hlj (congrArg Subtype.val h)
      simp only [splice_other i _ _ l hli, splice_other _ _ _ _ hk]

/-- The true-minus-false test at a marked atom equals the
deterministic two-slot difference for its absent-color base. -/
theorem positive_atomGap_of_notEigen {V : ι → Mat n} {i : ι} {v : Fin n → ℝ}
    (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n)) (rankOne : V i = vecMulVec v v)
    {k l : Fin n} (differentSlots : k ≠ l) {a : ℝ} (aPos : 0 < a) (aNe : a ≠ 1)
    (o : Rest i → Prop)
    (notEigen : ∀ t : ℝ, coloredProp V (splice i o False) *ᵥ v ≠ t • v) :
    0 < atomGap k {l} (fun _ => a) V i o := by
  let X := coloredProp V (splice i o False)
  have hx : 0 ≤ X := (coloredProp_mem_interval hV total (splice i o False)).1
  have upper : X + vecMulVec v v ≤ 1 := by
    change coloredProp V (splice i o False) + vecMulVec v v ≤ 1
    rw [← rankOne, ← coloredProp_splice_true hV total]
    exact (coloredProp_mem_interval hV total (splice i o True)).2
  have deterministic := eq5_difference_pos k l differentSlots aPos aNe X v hx upper notEigen
  have same (Y : Mat n) :
      response k {l} (fun _ => a) (vecMulVec v v) Y =
        mixed (comparisonSlots k l v (reweight a Y)) := by
    unfold response
    congr 1
    funext s
    simp only [testSlots, comparisonSlots, Finset.mem_singleton]
  unfold atomGap atomTest
  rw [coloredProp_splice_true hV total, rankOne]
  simpa only [same] using deterministic

/-- After freezing all labels other than the two designated
coordinates, one of the two choices of the second color gives
a strictly positive bracket in (5). Fubini with the actual
Bernoulli law, not a single zero-mass infinite configuration,
now proves positivity of the averaged bracket. -/
theorem positive_expected_atomGap [Countable ι]
    {V : ι → Mat n} (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n))
    (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1)
    {i j : ι} (pairDifferent : i ≠ j) {v w : Fin n → ℝ}
    (first : V i = vecMulVec v v) (other : V j = vecMulVec w w)
    (notParallel : ∀ t : ℝ, w ≠ t • v) (notOrthogonal : v ⬝ᵥ w ≠ 0)
    {k l : Fin n} (differentSlots : k ≠ l) {a : ℝ} (aPos : 0 < a) (aNe : a ≠ 1) :
    0 < ∫ o, atomGap k {l} (fun _ => a) V i o ∂propColorLaw (Rest i) p := by
  let j' : Rest i := ⟨j,pairDifferent.symm⟩
  have positive (s : Fin n) (_ : s ∈ ({l} : Finset (Fin n))) : 0 < (fun _ : Fin n => a) s := aPos
  refine integral_pos_of_one_positive_color j' p p0 p1 (measurable_atomGap k {l} (fun _ => a) V i)
    (integrable_atomGap (k := k) positive p hV total i) (atomGap_nonneg positive hV total i) ?_
  intro o
  let X := coloredProp V (splice i (splice j' o False) False)
  have addOther :
      coloredProp V (splice i (splice j' o True) False) = X + vecMulVec w w := by
    rw [← other]
    exact frozen_subseries_add_other hV total pairDifferent.symm o
  rcases toggle_rankOne_not_eigen X v w notParallel notOrthogonal with absent | present
  · exact Or.inr (positive_atomGap_of_notEigen hV total first differentSlots aPos aNe
      (splice j' o False) absent)
  · apply Or.inl (positive_atomGap_of_notEigen hV total first differentSlots aPos aNe
      (splice j' o True) ?_)
    rw [addOther]
    exact present

/-- Strict one-anchor replacement when exactly one distinct
reweighting remains, under the genuine full countable product. -/
theorem strict_replacement_prop [Countable ι]
    (p : I) (p0 : 0 < (p : ℝ)) (p1 : (p : ℝ) < 1)
    (V : ι → Mat n) (hV : ∀ j, 0 ≤ V j) (total : HasSum V (1 : Mat n))
    (witness : HasWitness V) {k l : Fin n} (differentSlots : k ≠ l)
    {a : ℝ} (aPos : 0 < a) (aNe : a ≠ 1) :
    (p : ℝ) * (∫ η, response k {l} (fun _ => a) 1 (coloredProp V η) ∂propColorLaw ι p) <
      ∫ η, response k {l} (fun _ => a) (coloredProp V η) (coloredProp V η) ∂propColorLaw ι p := by
  obtain ⟨i, j, v, w, different, first, other, notParallel, notOrthogonal⟩ := witness
  let C j := ∫ η, centeredAtom p k {l} (fun _ => a) V j η ∂propColorLaw ι p
  have positive (s : Fin n) (_ : s ∈ ({l} : Finset (Fin n))) : 0 < (fun _ : Fin n => a) s := aPos
  have bracket := positive_expected_atomGap hV total p p0 p1 different first other
    notParallel notOrthogonal differentSlots aPos aNe
  have term : 0 < C i := by
    rw [show C i = ∫ η, centeredAtom p k {l} (fun _ => a) V i η ∂propColorLaw ι p from rfl,
      centeredAtom_integral positive p hV total i]
    exact mul_pos (mul_pos p0 (sub_pos.mpr p1)) bracket
  have allTerms (j : ι) : 0 ≤ C j := centeredAtom_expectation_nonneg positive p hV total j
  have series := expected_gap_hasSum (k := k) positive p hV total
  have compare := sum_le_hasSum ({i} : Finset ι) (fun j _ => allTerms j) series
  exact sub_pos.mp (term.trans_le (by simpa only [Finset.sum_singleton, C] using compare))

end
end KiwiLean.R192.StrictCountableReplacement
