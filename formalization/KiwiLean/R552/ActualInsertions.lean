import KiwiLean.R552.BlockCompletions
import KiwiLean.R552.FixedInsertions

/-! # SPARSE §1 for actual finite graph matchings

The endpoints can consume any left/right budgets, including imbalanced
ones. A prescribed edge does not have to be an edge of the reference
graph. The bound applies in particular to completions of wrong edges.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Polynomial
noncomputable section
namespace KiwiLean.R552

variable {q d : ℕ} {G : SimpleGraph (BlockVertices q d)}

/-- Exact uniform completion upper bound with arbitrary prescribed edges. -/
theorem fixed_insertions_actual {F : Finset (Sym2 (BlockVertices q d))}
    (hd : 0 < d) (hF : IsMatching G F) (k : ℕ) :
    (fixedCompletionCount (blockGraph q d) F k : ℝ) ≤
      (Real.exp 1 / d)^F.card * (matchingCount (blockGraph q d) (k+F.card) : ℝ) := by
  let a := fun i : Fin q => (removedLeft F i).card
  let b := fun i : Fin q => (removedRight F i).card
  have ha (i : Fin q) : a i ≤ d := by
    simpa [a] using Finset.card_le_univ (removedLeft F i)
  have hb (i : Fin q) : b i ≤ d := by
    simpa [b] using Finset.card_le_univ (removedRight F i)
  have ht : ∑ i, (a i + b i) = 2 * F.card :=
    (removed_card F).trans (covered_card hF)
  rw [fixedCompletionCount_blockGraph,matchingCount_blockGraph]
  exact Sparse.fixed_insertions_coeff hd ha hb ht k

/-- Count actual size-k+h matchings which contain a fixed h-edge set and
have only reference-block edges in the completion. -/
theorem prescribed_matching_upper {F : Finset (Sym2 (BlockVertices q d))}
    (hd : 0 < d) (hF : IsMatching G F) (k : ℕ) :
    (Nat.card {J : SizedMatching G (k + F.card) //
        F ⊆ J.1 ∧ ∀ e ∈ J.1 \ F, e ∈ (blockGraph q d).edgeSet} : ℝ) ≤
      (Real.exp 1 / d)^F.card * (matchingCount (blockGraph q d) (k+F.card) : ℝ) := by
  exact le_trans (by exact_mod_cast containing_le_completions G (blockGraph q d) F k)
    (fixed_insertions_actual hd hF k)

#print axioms fixed_insertions_actual
#print axioms prescribed_matching_upper
end KiwiLean.R552
