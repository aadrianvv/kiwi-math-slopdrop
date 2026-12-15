module

public import KiwiLean.R401.GradedScalarExtension
public import KiwiLean.R401.ColexNecessity
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-!
# R401 §3: choose the generic pencil over the algebraic closure

The colex necessities refer only to dimensions and the finite
monomial count. They can therefore be proved after honest base
change and reused over the original field, including when it is
finite. The only external growth input is ordinary Macaulay over
the chosen infinite extension; no claim to prove it is made here.
-/

namespace KiwiLean.R401.ColexNecessityOverClosure

open Module
open ColexShadow Monomial PencilNecessity FreeVariableHilbert
open GradedScalarExtension ColexNecessity

variable {K A L : Type*} [Field K] [CommRing A] [Algebra K A] [FiniteDimensional K A]

/-- A genuine infinite scalar extension is sufficient for the
source's colex necessity, with no change in the original Hilbert entries. -/
theorem exists_feasible_prefix_after_extension [Field L] [Algebra K L] [Infinite L]
    (growth : MacaulayHilbertGrowth L) {d : ℕ} (S : GradedSource K A d)
    (above : S.piece (d+1)=⊥) {i j : ℕ} (iPos : 0 < i) (before : i < j)
    (half : 2*j ≤ d) (char : GoodCharacteristic K d) :
    let n := finrank K (S.piece i)
    ∃ M, M ≤ Fintype.card (Monomial (n+1) (d-i)) ∧
      let P := initialPrefix (n+1) (d-i) M
      M+(lowerShadowFinset i P).card ≤ n ∧
        (lowerShadowFinset j P).card+(lowerShadowFinset (d-j) P).card+
          (n-M-(lowerShadowFinset i P).card) ≤ finrank K (S.piece j) := by
  let bound (n k : ℕ) : Prop := ∃ M, M ≤ Fintype.card (Monomial (n+1) (d-i)) ∧
    let P := initialPrefix (n+1) (d-i) M
    M+(lowerShadowFinset i P).card ≤ n ∧
      (lowerShadowFinset j P).card+(lowerShadowFinset (d-j) P).card+
        (n-M-(lowerShadowFinset i P).card) ≤ k
  change bound (finrank K (S.piece i)) (finrank K (S.piece j))
  have extended : bound (finrank L ((extendSource L S).piece i))
      (finrank L ((extendSource L S).piece j)) :=
    exists_feasible_prefix_below_entry growth (extendSource L S)
      (extendSource_aboveTop L S above) iPos before half (extend_goodCharacteristic L char)
  rw [extendSource_finrank,extendSource_finrank] at extended
  exact extended

/-- The extension used in the source can be chosen literally as the
algebraic closure, preserving the original field and parameters in
the resulting numerical statement. -/
theorem exists_feasible_prefix_over_original_field
    (growth : MacaulayHilbertGrowth (AlgebraicClosure K)) {d : ℕ} (S : GradedSource K A d)
    (above : S.piece (d+1)=⊥) {i j : ℕ} (iPos : 0 < i) (before : i < j)
    (half : 2*j ≤ d) (char : GoodCharacteristic K d) :
    let n := finrank K (S.piece i)
    ∃ M, M ≤ Fintype.card (Monomial (n+1) (d-i)) ∧
      let P := initialPrefix (n+1) (d-i) M
      M+(lowerShadowFinset i P).card ≤ n ∧
        (lowerShadowFinset j P).card+(lowerShadowFinset (d-j) P).card+
          (n-M-(lowerShadowFinset i P).card) ≤ finrank K (S.piece j) :=
  exists_feasible_prefix_after_extension growth S above iPos before half char

end KiwiLean.R401.ColexNecessityOverClosure
