import KiwiLean.R401.HomogenizedIdealProfile
import KiwiLean.R401.DescendingBinaryOrderIdeal
import KiwiLean.R401.FixedCodimension

/-!
# R401 §7: actual simultaneous strict drops, with every extra codimension

Use the concrete two-variable order ideal, homogenize its terms,
and tag each by its own fresh variable. Its filtered counts give the
entire first-half profile in one actual algebra. Each extra pure
power adds one to every interior entry without changing a single drop.
-/

namespace KiwiLean.R401.DescendingHalfRealization

open FixedCodimension ProjectionSimultaneous PencilNecessity
open HomogenizedIdealProfile DescendingBinaryOrderIdeal AdjacentDropClosedForms

noncomputable section

universe u
variable {K : Type u} [Field K]

/-- The concrete tagged two-variable algebra realizes the strict
chain at every codimension at or above the arithmetic candidate. -/
theorem realized_descending_half {d n : ℕ} (socle : 4 ≤ d)
    (char : GoodCharacteristic K d)
    (bound : candidateHilbert d (d/2-1) 1 ≤ n) :
    ∃ h ∈ HilbertVectors K d n, ∀ r, 1 ≤ r → r < d/2 → h (r+1) < h r := by
  let i := d/2-1
  let A := orderIdeal d i
  let p := n-candidateHilbert d i 1
  have half : 2*(i+1) ≤ d := by dsimp [i]; omega
  have closed : DownwardClosed A := orderIdeal_downward half
  have fits : ∀ a ∈ A, exponentDegree a ≤ d-1 := orderIdeal_fits half
  have nonempty : A.Nonempty := orderIdeal_nonempty half
  have profile (r : ℕ) (pos : 0 < r) (inside : r < d) :
      idealProfile d A p r = candidateHilbert d i r + p := by
    have reflected : d-r < d := by omega
    change (lowTerms A r).card + (lowTerms A (d-r)).card + p =
      cumulative d i r + cumulative d i (d-r) + p
    have left : (lowTerms A r).card = cumulative d i r :=
      orderIdeal_filtration_card half inside
    have right : (lowTerms A (d-r)).card = cumulative d i (d-r) :=
      orderIdeal_filtration_card half reflected
    rw [left, right]
  obtain ⟨W⟩ := realized_ideal_profile (by omega : 2 ≤ d) A p closed fits nonempty char
  have head : idealProfile d A p 1 = n := by
    rw [profile 1 (by decide) (by omega)]
    exact Nat.add_sub_of_le bound
  have actual : ProfileWitness K d 1 n (idealProfile d A p) :=
    cast (congrArg (fun m => ProfileWitness K d 1 m (idealProfile d A p)) head) W
  have same (r : ℕ) (r1 : 1 ≤ r) (rHalf : 2*r ≤ d) :
      fullVector actual r = idealProfile d A p r := by
    rcases eq_or_lt_of_le r1 with eq | lt
    · subst r
      exact actual.first.trans head.symm
    · exact actual.firstHalf r lt rHalf
  refine ⟨fullVector actual, ⟨_,actual,rfl⟩,?_⟩
  intro r r1 small
  rw [same (r+1) (by omega) (by omega), same r r1 (by omega),
    profile (r+1) (by omega) (by omega), profile r (by omega) (by omega)]
  have next := candidateHilbert_drop half (r := r+1) (by omega) (by dsimp [i]; omega)
  rw [Nat.add_sub_cancel] at next
  omega

end

end KiwiLean.R401.DescendingHalfRealization

#print axioms KiwiLean.R401.DescendingHalfRealization.realized_descending_half
