import KiwiLean.R401.HomogenizedIdealProfile
import KiwiLean.R401.DescendingBinaryOrderIdeal
import KiwiLean.R401.FixedCodimension

/-!
# R401 §7: a first-drop threshold reached along a unit-drop chain

For each admissible i, not just the last pair before the midpoint,
the same concrete order ideal gives h_i equal to the first-drop
minimum and gives unit drops at every step 2 through i+1.
-/

namespace KiwiLean.R401.IntermediateFirstDrop

open FixedCodimension ProjectionSimultaneous PencilNecessity
open HomogenizedIdealProfile DescendingBinaryOrderIdeal AdjacentDropClosedForms

noncomputable section

universe u
variable {K : Type u} [Field K]

/-- One actual graded Artinian Gorenstein algebra attains the exact
intermediate threshold and all its earlier unit drops simultaneously. -/
theorem intermediate_first_drop_threshold_with_unit_initial_chain {d i : ℕ}
    (char : GoodCharacteristic K d) (iPos : 0 < i) (half : 2*(i+1) ≤ d) :
    ∃ h ∈ HilbertVectors K d (firstDropCost d i + (i-1)),
      h i = firstDropCost d i ∧
      ∀ r, 2 ≤ r → r ≤ i+1 → h (r-1) = h r + 1 := by
  let A := orderIdeal d i
  have closed : DownwardClosed A := orderIdeal_downward half
  have fits : ∀ a ∈ A, exponentDegree a ≤ d-1 := orderIdeal_fits half
  have nonempty : A.Nonempty := orderIdeal_nonempty half
  have profile (r : ℕ) (pos : 0 < r) (inside : r < d) :
      idealProfile d A 0 r = candidateHilbert d i r := by
    have reflected : d-r < d := by omega
    change (lowTerms A r).card + (lowTerms A (d-r)).card + 0 =
      cumulative d i r + cumulative d i (d-r)
    have left : (lowTerms A r).card = cumulative d i r :=
      orderIdeal_filtration_card half inside
    have right : (lowTerms A (d-r)).card = cumulative d i (d-r) :=
      orderIdeal_filtration_card half reflected
    rw [left, right, Nat.add_zero]
  obtain ⟨W⟩ := realized_ideal_profile (by omega : 2 ≤ d) A 0 closed fits nonempty char
  have head : idealProfile d A 0 1 = firstDropCost d i + (i-1) := by
    rw [profile 1 (by decide) (by omega)]
    exact (candidateHilbert_first half (r := i) iPos (Nat.le_succ i)).trans
      (congrArg (fun m => m+(i-1)) (candidateHilbert_at_firstDrop half))
  have actual : ProfileWitness K d 1 (firstDropCost d i+(i-1)) (idealProfile d A 0) :=
    cast (congrArg (fun m => ProfileWitness K d 1 m (idealProfile d A 0)) head) W
  have same (r : ℕ) (r1 : 1 ≤ r) (rEnd : r ≤ i+1) :
      fullVector actual r = candidateHilbert d i r := by
    have agrees : fullVector actual r = idealProfile d A 0 r := by
      rcases eq_or_lt_of_le r1 with eq | lt
      · subst r
        exact actual.first.trans head.symm
      · exact actual.firstHalf r lt (by omega)
    exact agrees.trans (profile r (by omega) (by omega))
  refine ⟨fullVector actual, ⟨_,actual,rfl⟩, ?_, ?_⟩
  · exact (same i iPos (Nat.le_succ i)).trans (candidateHilbert_at_firstDrop half)
  · intro r lower upper
    rw [same (r-1) (by omega) (by omega), same r (by omega) upper]
    exact candidateHilbert_drop half lower upper

end

end KiwiLean.R401.IntermediateFirstDrop

#print axioms KiwiLean.R401.IntermediateFirstDrop.intermediate_first_drop_threshold_with_unit_initial_chain
