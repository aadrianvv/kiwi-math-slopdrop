module

public import KiwiLean.R401.GorensteinProjection

@[expose] public section

/-!
# R401 equation (1): simultaneous attainment of its exact endpoints

For any fixed i,d,n there are two actual algebras, one attaining all
left endpoints and one all right endpoints as j varies in the first
half. This bridges the independently proved common-minimizing and
untrimmed-upper constructions to the exact names in equation (1).
The constructions need no external Macaulay proof; optimality
among all sources is the universal half of GorensteinProjection.
-/

namespace KiwiLean.R401.ProjectionSimultaneous

open Module MvPolynomial
open ColexShadow Monomial LowerInterval
open GorensteinProjection GorensteinLowerEndpoint GorensteinUpperEndpoint
open CartesianNewton CartesianApolar ApolarAlgebra
open TaggedApolarForm TaggedApolarRank TaggedTraceShape PencilNecessity

noncomputable section

universe u
variable {K : Type u} [Field K]

/-- Keep an actual data-bearing algebra that realizes all prescribed
first-half entries simultaneously. -/
structure ProfileWitness (K : Type u) [Field K] (d i n : ℕ) (value : ℕ → ℕ) where
  carrier : Type u
  [ring : CommRing carrier]
  [algebra : Algebra K carrier]
  [finite : FiniteDimensional K carrier]
  source : GradedSource K carrier d
  artinian : IsArtinianRing carrier
  grading : Nonempty (GradedAlgebra source.piece)
  aboveTop : source.piece (d+1)=⊥
  first : finrank K (source.piece i)=n
  firstHalf : ∀ j, i < j → 2*j ≤ d → finrank K (source.piece j)=value j

/-- The same actual coefficient-one form gives the exact least
endpoint in every relevant second degree. -/
theorem simultaneous_exact_lower {d i n : ℕ}
    (good : ∀ a, 0 < a → a ≤ d → (a : K) ≠ 0)
    (iPos : 0 < i) (nontrivialRange : 2*(i+1)≤d) (nPos : 0 < n) :
    Nonempty (ProfileWitness K d i n (fun j => colexLower d i j n)) := by
  obtain ⟨M,room,feasible,optimal⟩ := exists_common_feasible_minimizer (n:=n) nontrivialRange
  let P := initialPrefix (n+1) (d-i) M
  let W := Fin (n-M-(lowerShadowFinset i P).card)
  let F : MvPolynomial (Vars (Fin (n+2)) P W) K := form d (paddedTerms P (i-1))
  let top := ordinaryTop d F
  have ranks (j : ℕ) (ij : i < j) (half : 2*j ≤ d) :
      finrank K (grade top i)=n ∧ finrank K (grade top j)=candidate (n+1) d i j n M := by
    obtain ⟨_,rankI,rankJ⟩ := colex_form_hilbert_pair (K:=K) (n+1) d i j n M
      iPos ij half good room feasible
    rw [grade_finrank,grade_finrank]
    exact ⟨rankI,rankJ⟩
  have rankI := (ranks (i+1) (Nat.lt_succ_self i) nontrivialRange).1
  have nonzero := top_ne_zero_of_positive_grade top i (rankI.symm ▸ nPos)
  let _ : FiniteDimensional K (AlgebraOf top) := algebra_finite top
  refine ⟨{ carrier := AlgebraOf top
            source := gradedSource top nonzero
            artinian := algebra_artinian top
            grading := ⟨standardGrading top⟩
            aboveTop := grade_above top (Nat.lt_succ_self d)
            first := rankI
            firstHalf := ?_ }⟩
  intro j before half
  change finrank K (grade top j)=colexLower d i j n
  rw [(ranks j before half).2]
  apply le_antisymm _ (colexLower_le_candidate feasible)
  obtain ⟨N,fN,value⟩ := colexLower_spec d i j n
  exact (optimal N fN j before.le half).trans_eq value

/-- The same actual untrimmed Cartesian point algebra gives the
iterated numerical Macaulay endpoint at every first-half degree. -/
theorem simultaneous_exact_upper {d i n : ℕ}
    (good : ∀ a, 0 < a → a ≤ d → (a : K) ≠ 0)
    (iPos : 0 < i) (nontrivialRange : 2*(i+1)≤d) (nPos : 0 < n) :
    Nonempty (ProfileWitness K d i n (fun j => colexUpper i j n)) := by
  let mid := d/2
  have imid : i ≤ mid := by dsimp [mid]; omega
  have half : 2*mid ≤ d := by dsimp [mid]; omega
  obtain ⟨U,closed,all,counts⟩ := exists_untrimmed_upper_exponentSet (n:=n) iPos imid
  let top := pointTop K U d
  have ranks (r : ℕ) (ir : i ≤ r) (rmid : r ≤ mid) :
      finrank K (grade top r) = colexUpper i r n :=
    (pointQuotient_grade_finrank good U closed (by omega)
      (fun a ha => (all a ha).trans (by omega))).trans (counts r ir rmid)
  have rankI : finrank K (grade top i) = n := by
    simpa only [colexUpper,Nat.sub_self,CartesianColex.iteratedRaise] using ranks i le_rfl imid
  have nonzero := top_ne_zero_of_positive_grade top i (rankI.symm ▸ nPos)
  let _ : FiniteDimensional K (AlgebraOf top) := algebra_finite top
  refine ⟨{ carrier := AlgebraOf top
            source := gradedSource top nonzero
            artinian := algebra_artinian top
            grading := ⟨standardGrading top⟩
            aboveTop := grade_above top (Nat.lt_succ_self d)
            first := rankI
            firstHalf := ?_ }⟩
  intro j before firstHalf
  exact ranks j before.le (by dsimp [mid]; omega)

end

end KiwiLean.R401.ProjectionSimultaneous
