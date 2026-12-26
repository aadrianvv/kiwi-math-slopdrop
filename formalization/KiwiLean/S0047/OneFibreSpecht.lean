import KiwiLean.S0047.SquareFiberOneCut
import KiwiLean.S0047.SourceSquareSpecht
import KiwiLean.S0047.IdentityCut

/-! A literal signed Specht-square test that reads the source only at identity:
cancel all involution classes together, and price every other square by its centralizer. -/
namespace KiwiLean.S0047.TargetSquareFibers
open Finset OAI.Saxl
noncomputable section

def classSign (u : Multiset ℕ) : ℤ := (-1)^(u.sum+u.card)

theorem classSign_correct {n : ℕ} (g : Equiv.Perm (Fin n)) : (classSign g.cycleType : ℂ) = signC g := by
  rw [signC_def, Equiv.Perm.sign_of_cycleType]
  simp [classSign]

def invCharge (n : ℕ) (y : Multiset ℕ → ℤ) : ℤ :=
  ∑ i ∈ (reducedCycleTypes n).filter (fun i => squareClass i = 0), (classSize n i:ℤ) * y i

def otherCharge (n : ℕ) (y : Multiset ℕ → ℤ) : ℤ :=
  ∑ i ∈ (reducedCycleTypes n) \ (reducedCycleTypes n).filter (fun i => squareClass i = 0),
    (classSize n i:ℤ) * |y i| * centralizerFloor n (squareClass i)

theorem actual_one_fibre {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ)
    (sc : α.transpose = α) (x y : Multiset ℕ → ℤ)
    (hx : ∀ g : Equiv.Perm (Fin n), (x g.cycleType : ℂ) = (spechtRep a).character g)
    (hy : ∀ g : Equiv.Perm (Fin n), (y g.cycleType : ℂ) = (spechtRep t).character g) (L : ℤ)
    (lo : ∀ i ∈ reducedCycleTypes n, i≠0 → classSign i = -1 ∨ L ≤ y i)
    (gap : |x 0| * |invCharge n y| + otherCharge n y < (x 0)^2*(y 0 - L) + L*(n.factorial:ℤ)) :
    ∀ p : Bool, 0 < signedMultiplicity a t p := by
  let _ := specht_irreducible a
  have nx : norm (reducedCycleTypes n) (classSize n) x = (n.factorial : ℤ) := by
    apply irreducible_integer_energy (spechtRep a)
    intro u hu
    simpa only [cycleRep_realizes hu] using hx (cycleRep n u)
  have e0 : (0 : Multiset ℕ) ∈ reducedCycleTypes n := by
    simpa only [Equiv.Perm.cycleType_one] using cycleType_mem (1 : Equiv.Perm (Fin n))
  apply true_positive_from_two a t x y hx hy
  apply one_fibre_both (D:=centralizerFloor n) e0
  · intro i hi hne
    rcases lo i hi hne with neg | ge
    · left
      have z := classSign_correct (cycleRep n i)
      rw [cycleRep_realizes hi,neg] at z
      have H := hx (cycleRep n i)
      rw [cycleRep_realizes hi,self_odd_zero a sc _ (by simpa using z.symm)] at H
      exact_mod_cast H
    · exact Or.inr ge
  · intro i hi _
    have h := square_inside (n:=n) i hi
    have pr := weight_mul_centralizerDen h
    have po : 0 < classSize n (squareClass i) := by
      by_contra! hn
      have E : classSize n (squareClass i) = 0 := by omega
      rw [E,zero_mul] at pr
      exact (Nat.factorial_ne_zero n) pr.symm
    exact row_entry_abs h po pr nx
  · unfold oneCharge floor
    simpa only [classSize_empty, Nat.cast_one, one_mul, nx,invCharge,otherCharge] using gap

#print axioms actual_one_fibre
end
end KiwiLean.S0047.TargetSquareFibers
