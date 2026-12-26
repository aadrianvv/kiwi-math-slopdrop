import KiwiLean.S0047.TargetSquareSelective
import KiwiLean.S0047.SpechtCertificate
import KiwiLean.S0047.SignTransfer

/-! A selected-class criterion for genuine complex Specht square multiplicities.
Only the values of the source on the selected classes, its irreducible norm,
and its self-conjugacy enter the two integer inequalities. -/
namespace KiwiLean.S0047.TargetSquareFibers
open Finset OAI.Saxl
noncomputable section

def squareClass (u : Multiset ℕ) := u.bind (reducedPowerPiece 2)

theorem square_inside {n : ℕ} (u : Multiset ℕ) (hu : u ∈ reducedCycleTypes n) :
    squareClass u ∈ reducedCycleTypes n := by
  have H := cycleType_mem ((cycleRep n u)^2)
  simpa only [reducedCycleType_sq, cycleRep_realizes hu, squareClass] using H

theorem self_odd_zero {n : ℕ} {α : YoungDiagram} (a : Tableau n α)
    (sc : α.transpose = α) (g : Equiv.Perm (Fin n)) (odd : signC g = -1) :
    (spechtRep a).character g = 0 := by
  have T := congrFun (specht_char_shape sc (transposeTableau a) a) g
  have E := char_specht_transpose a g
  rw [odd, T] at E
  linear_combination E / 2

def pricedFloor {n : ℕ} (t : Finset (Multiset ℕ)) (x y : Multiset ℕ → ℤ) (L : ℤ) : ℤ :=
  pair t (classSize n) (fun i => (x i)^2) y + L * ((n.factorial : ℤ) - norm t (classSize n) x)

theorem true_positive_from_two {n : ℕ} {α μ : YoungDiagram}
    (a : Tableau n α) (t : Tableau n μ) (x y : Multiset ℕ → ℤ)
    (hx : ∀ g : Equiv.Perm (Fin n), (x g.cycleType : ℂ) = (spechtRep a).character g)
    (hy : ∀ g : Equiv.Perm (Fin n), (y g.cycleType : ℂ) = (spechtRep t).character g)
    (P : 0 < pair (reducedCycleTypes n) (classSize n) (fun u => (x u)^2) y +
              pair (reducedCycleTypes n) (classSize n) (x ∘ squareClass) y ∧
         0 < pair (reducedCycleTypes n) (classSize n) (fun u => (x u)^2) y -
              pair (reducedCycleTypes n) (classSize n) (x ∘ squareClass) y) :
    ∀ p : Bool, 0 < signedMultiplicity a t p := by
  intro p
  have full : 0 < correlation (reducedCycleTypes n) (classSize n) (twiceSignedRow p x) y := by
    cases p with
    | false =>
      apply (lt_of_lt_of_eq P.2)
      unfold pair correlation
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply, twiceSignedRow, squareClass, Bool.false_eq_true, ite_false]
      ring
    | true =>
      apply (lt_of_lt_of_eq P.1)
      unfold pair correlation
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply, twiceSignedRow, squareClass, ite_true]
      ring
  apply signedMultiplicity_pos_of_class_certificate a t p x y hx hy (reducedCycleTypes n) (by rfl) full
  simpa only [sub_self, zero_mul] using sq_pos_of_pos full

theorem actual_signed_both {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ)
    (sc : α.transpose = α) (x y b : Multiset ℕ → ℤ)
    (hx : ∀ g : Equiv.Perm (Fin n), (x g.cycleType : ℂ) = (spechtRep a).character g)
    (hy : ∀ g : Equiv.Perm (Fin n), (y g.cycleType : ℂ) = (spechtRep t).character g)
    (kept : Finset (Multiset ℕ)) (hk : kept ⊆ reducedCycleTypes n) (L : ℤ)
    (tail : ∀ u ∈ reducedCycleTypes n \ kept, signC (cycleRep n u) = -1 ∨ L ≤ y u)
    (push : Pushes (reducedCycleTypes n) (classSize n) squareClass y b)
    (hp : 0 < pricedFloor (n := n) kept x y L)
    (gap : (n.factorial : ℤ) * norm (reducedCycleTypes n) (classSize n) b <
      (pricedFloor (n := n) kept x y L)^2) :
    ∀ p : Bool, 0 < signedMultiplicity a t p := by
  let _ := specht_irreducible a
  have nx : norm (reducedCycleTypes n) (classSize n) x = (n.factorial : ℤ) := by
    apply irreducible_integer_energy (spechtRep a)
    intro u hu
    simpa only [cycleRep_realizes hu] using hx (cycleRep n u)
  have cut : cutFloor (reducedCycleTypes n) kept (classSize n) x y L = pricedFloor (n := n) kept x y L := by
    simp only [cutFloor, pricedFloor, nx]
  have z (u : Multiset ℕ) (hu : u ∈ reducedCycleTypes n \ kept) : x u = 0 ∨ L ≤ y u := by
    rcases tail u hu with odd | ge
    · left
      have H := hx (cycleRep n u)
      rw [cycleRep_realizes (Finset.mem_sdiff.mp hu).1, self_odd_zero a sc _ odd] at H
      exact_mod_cast H
    · exact Or.inr ge
  have P := selective_both hk z (square_inside (n := n)) push
    (by simpa only [cut] using hp) (by simpa only [cut, nx] using gap)
  exact true_positive_from_two a t x y hx hy P

#print axioms actual_signed_both
end
end KiwiLean.S0047.TargetSquareFibers
