module

public import KiwiLean.R401.TaggedApolarForm
public import KiwiLean.R401.ApolarAlgebra

@[expose] public section

/-!
# Realize the exact colex Hilbert pair in a standard graded Artinian quotient

The coefficient-one form provides the two prescribed Hilbert entries.
A positive first entry supplies a nonzero trace, so the actual quotient
inherits the grading and complementary pairing proved for apolar algebras.
-/

namespace KiwiLean.R401.ColexArtinianRealization

open Module MvPolynomial ColexShadow Monomial ColexRealizationShadow
open ApolarTrace ApolarAlgebra TaggedApolarForm TaggedApolarRank TaggedTraceShape PencilNecessity

variable {K : Type*} [Field K]

theorem realized_colex_hilbert_pair (v d i j n M : ℕ)
    (hi : 0 < i) (before : i < j) (half : 2*j ≤ d) (positive : 0 < n)
    (good : ∀ k, 0 < k → k ≤ d → (k : K) ≠ 0)
    (fits : M ≤ Fintype.card (Monomial v (d-i)))
    (feasible : M+(lowerShadowFinset i (initialPrefix v (d-i) M)).card ≤ n) :
    let P := initialPrefix v (d-i) M
    let W := Fin (n-M-(lowerShadowFinset i P).card)
    let F : MvPolynomial (Vars (Fin (v+1)) P W) K := form d (paddedTerms P (i-1))
    let top := ordinaryTop d F
    IsArtinianRing (AlgebraOf top) ∧ Nonempty (GradedAlgebra (grade top)) ∧
    ∃ S : GradedSource K (AlgebraOf top) d,
      finrank K (S.piece i) = n ∧
      finrank K (S.piece j) = (lowerShadowFinset j P).card +
        (lowerShadowFinset (d-j) P).card + (n-M-(lowerShadowFinset i P).card) := by
  intro P W F top
  obtain ⟨_, entry_i, entry_j⟩ :=
    colex_form_hilbert_pair (K:=K) v d i j n M hi before half good fits feasible
  have rank_i : finrank K (grade top i) = n := by
    rw [grade_finrank]
    exact entry_i
  have nonzero : top ≠ 0 :=
    top_ne_zero_of_positive_grade top i (rank_i.symm ▸ positive)
  refine ⟨algebra_artinian top, ⟨standardGrading top⟩,
    gradedSource top nonzero, rank_i, ?_⟩
  change finrank K (grade top j) = _
  rw [grade_finrank]
  exact entry_j

end KiwiLean.R401.ColexArtinianRealization
