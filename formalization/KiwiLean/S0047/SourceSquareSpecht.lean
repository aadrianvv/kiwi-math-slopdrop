import KiwiLean.S0047.TargetSquareSpecht
import KiwiLean.S0047.SourceSquareColumnFloor
import KiwiLean.S0047.SupportCatalogue

/-! Source-only omitted-class bounds for actual irreducible complex Specht
targets. Neither the centralizer envelope nor the target norm is a hypothesis.
This variant does not need the source shape to be self-conjugate. -/
namespace KiwiLean.S0047.TargetSquareFibers
open Finset OAI.Saxl
noncomputable section

def centralizerFloor (n : ℕ) (u : Multiset ℕ) : ℤ := Nat.sqrt (centralizerDen n u)

theorem true_source_envelope {n : ℕ} {α μ : YoungDiagram}
    (a : Tableau n α) (t : Tableau n μ) (x y : Multiset ℕ → ℤ)
    (hx : ∀ g : Equiv.Perm (Fin n), (x g.cycleType : ℂ) = (spechtRep a).character g)
    (hy : ∀ g : Equiv.Perm (Fin n), (y g.cycleType : ℂ) = (spechtRep t).character g)
    (kept : Finset (Multiset ℕ)) (hk : kept ⊆ reducedCycleTypes n)
    (hp : 0 < lowerBudget (reducedCycleTypes n) kept (classSize n) x y (centralizerFloor n))
    (gap : norm (reducedCycleTypes n) (classSize n) (x ∘ squareClass) * (n.factorial : ℤ) <
      (lowerBudget (reducedCycleTypes n) kept (classSize n) x y (centralizerFloor n))^2) :
    ∀ p : Bool, 0 < signedMultiplicity a t p := by
  let _ := specht_irreducible t
  have E : norm (reducedCycleTypes n) (classSize n) y = (n.factorial : ℤ) := by
    apply irreducible_integer_energy (spechtRep t)
    intro u hu
    simpa only [cycleRep_realizes hu] using hy (cycleRep n u)
  have prices (u : Multiset ℕ) (hu : u ∈ reducedCycleTypes n) :
      0 < classSize n u ∧ classSize n u * centralizerDen n u = n.factorial := by
    have H := weight_mul_centralizerDen hu
    refine ⟨?_, H⟩
    by_contra! h
    have h0 : classSize n u = 0 := by omega
    rw [h0, zero_mul] at H
    exact (Nat.factorial_ne_zero n) H.symm
  exact true_positive_from_two a t x y hx hy (exact_source_envelope hk prices E hp gap)

#print axioms true_source_envelope
end
end KiwiLean.S0047.TargetSquareFibers
