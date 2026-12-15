module

public import KiwiLean.R401.LowerInterval
public import KiwiLean.R401.ColexNecessity

@[expose] public section

/-!
# Every value from an existing low entry up to the diagonal is realized

This connects the actual colex necessity theorem to the proved
gap-free interval and actual graded Artinian realization. Ordinary
Macaulay growth is the only separate Hilbert-growth input.
-/

namespace KiwiLean.R401.LowerIntervalFromSource

open Module MvPolynomial ColexShadow Monomial LowerInterval
open ApolarAlgebra TaggedApolarForm TaggedApolarRank TaggedTraceShape PencilNecessity
open FreeVariableHilbert ColexNecessity

variable {K A : Type*} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  [FiniteDimensional K A]

theorem realized_artinian_of_source_le {d i j s : ℕ}
    (growth : MacaulayHilbertGrowth K) (S : GradedSource K A d)
    (aboveTop : S.piece (d+1) = ⊥) (hi : 0 < i) (ij : i < j) (half : 2*j ≤ d)
    (char : GoodCharacteristic K d)
    (positive : 0 < finrank K (S.piece i))
    (lower : finrank K (S.piece j) ≤ s) (upper : s ≤ finrank K (S.piece i)) :
    let n := finrank K (S.piece i)
    ∃ M,
      let P := initialPrefix (n+1) (d-i) M
      let W := Fin (n-M-(lowerShadowFinset i P).card)
      let F : MvPolynomial (Vars (Fin (n+2)) P W) K := form d (paddedTerms P (i-1))
      let top := ordinaryTop d F
      IsArtinianRing (AlgebraOf top) ∧ Nonempty (GradedAlgebra (grade top)) ∧
        ∃ T : GradedSource K (AlgebraOf top) d,
          finrank K (T.piece i) = n ∧ finrank K (T.piece j) = s := by
  intro n
  obtain ⟨N, room, feasible, bound⟩ :=
    exists_feasible_prefix_below_entry growth S aboveTop hi ij half char
  change N + shadowSize (n+1) (d-i) i N ≤ n at feasible
  change shadowSize (n+1) (d-i) j N + shadowSize (n+1) (d-i) (d-j) N +
    (n-N-shadowSize (n+1) (d-i) i N) ≤ finrank K (S.piece j) at bound
  have covered : (n : ℤ) - s ≤ drop (n+1) d i j N := by
    unfold drop
    omega
  obtain ⟨M, _, realized⟩ :=
    realized_artinian_lower_interval hi ij half (show 0 < n from positive)
      char.scalar_nonzero room feasible (show s ≤ n from upper) covered
  exact ⟨M, realized⟩

end KiwiLean.R401.LowerIntervalFromSource
