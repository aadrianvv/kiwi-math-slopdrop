import KiwiLean.S0047.RowClasses

/-! The integer class numerator gives the exact multiplicity in the actual complex Specht
tensor-flip eigenspace. In particular a zero numerator really is absence, not merely a failed
sufficient positivity test. -/
namespace KiwiLean.S0047
open Module Equiv Finset OAI.Saxl
noncomputable section

theorem rowNumerator_eq_signedMultiplicity {n : ℕ} {α μ : YoungDiagram}
    (a : Tableau n α) (t : Tableau n μ) (positive : Bool) (F : List ℕ → List ℕ → ℤ)
    (hx : ∀ g : Equiv.Perm (Fin n), (F α.rowLens (g.partition.parts.sort (· ≥ ·)) : ℂ) =
      (spechtRep a).character g)
    (hy : ∀ g : Equiv.Perm (Fin n), (F μ.rowLens (g.partition.parts.sort (· ≥ ·)) : ℂ) =
      (spechtRep t).character g) :
    rowNumerator n F α.rowLens μ.rowLens positive = (2 * n.factorial : ℤ) * signedMultiplicity a t positive := by
  classical
  let _ : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) := invertibleOfNonzero (by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial_ne_zero])
  let X := fun u => F α.rowLens (fullCycleRows n u)
  let Y := fun u => F μ.rowLens (fullCycleRows n u)
  have ex (g : Equiv.Perm (Fin n)) : (X g.cycleType : ℂ) = (spechtRep a).character g := by
    simpa only [X,fullCycleRows_perm] using hx g
  have ey (g : Equiv.Perm (Fin n)) : (Y g.cycleType : ℂ) = (spechtRep t).character g := by
    simpa only [Y,fullCycleRows_perm] using hy g
  have eX {u : Multiset ℕ} (hu : u ∈ reducedCycleTypes n) :
      (twiceSignedRow positive X u : ℂ) = ((spechtRep a).character (cycleRep n u))^2 +
        flipSign ℂ positive * (spechtRep a).character ((cycleRep n u)^2) := by
    have e := ex (cycleRep n u)
    have esq := ex ((cycleRep n u)^2)
    rw [reducedCycleType_sq,cycleRep_realizes hu] at esq
    rw [cycleRep_realizes hu] at e
    cases positive <;> simp [twiceSignedRow,flipSign,e,esq]
  have eY {u : Multiset ℕ} (hu : u ∈ reducedCycleTypes n) :
      (Y u : ℂ) = (spechtRep t).character (cycleRep n u)⁻¹ := by
    simpa only [Equiv.Perm.cycleType_inv,cycleRep_realizes hu] using ey (cycleRep n u)⁻¹
  have he : (signedMultiplicity a t positive : ℂ) = (n.factorial:ℂ)⁻¹ *
      ((2:ℂ)⁻¹ * (rowNumerator n F α.rowLens μ.rowLens positive : ℂ)) := by
    rw [signedMultiplicity, signedSquare_rank_cycle_sum, rowNumerator, rowClassCatalogue_eq]
    congr 1
    change _ = (2:ℂ)⁻¹ * (correlation _ _ (twiceSignedRow positive X) Y : ℂ)
    unfold correlation
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [eX hu,eY hu,nsmul_eq_mul]
    ring
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [he]
  field_simp [Nat.factorial_ne_zero]
end
#print axioms rowNumerator_eq_signedMultiplicity
end KiwiLean.S0047
