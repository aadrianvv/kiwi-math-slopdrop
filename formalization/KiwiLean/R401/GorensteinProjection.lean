module

public import KiwiLean.R401.GorensteinLowerEndpoint
public import KiwiLean.R401.GorensteinUpperEndpoint

@[expose] public section

/-!
# R401 equation (1): the exact two-entry projection

The lower endpoint is the least value of the actual feasible colex
expression. The upper endpoint is precisely iterated numerical
Macaulay raising. The universal direction uses ordinary homogeneous
Macaulay growth over the algebraic closure, now the single explicit
external premise. The opposite direction constructs an actual
apolar Artinian quotient over K for every integer in the interval:
the tagged-prefix walk below n, and the Cartesian point model
above n. No existence of a suitable quotient is assumed.

Here a standard graded Artinian Gorenstein source is represented
by its true grading and Artinian ring, degree-one generation, a
one-dimensional top part in degree d, and perfect complementary
trace pairing. A separate witness type retains the actual nonzero
top functional and its finite polynomial alphabet.
-/

namespace KiwiLean.R401.GorensteinProjection

open Module MvPolynomial
open ColexShadow Monomial ColexCompressionCapacity
open LowerInterval GorensteinLowerEndpoint GorensteinUpperEndpoint
open CartesianNewton CartesianNewtonRank CartesianApolar CartesianColex
open ApolarTrace ApolarAlgebra TaggedApolarForm TaggedApolarRank TaggedTraceShape
open PencilNecessity FreeVariableHilbert GradedScalarExtension ColexNecessityOverClosure

noncomputable section

/-- Feasible colex lengths for h_i=n. A fixed finite alphabet with
n+2 letters suffices; ColexAlphabet proves that all its shadow
counts equal those in any sufficiently enlarged alphabet. -/
def Feasible (d i n M : ℕ) : Prop :=
  M+shadowSize (n+1) (d-i) i M ≤ n

theorem zero_shadowSize (v D r : ℕ) : shadowSize v D r 0 = 0 := by
  classical
  have empty : initialPrefix v D 0 = ∅ := by ext w; simp
  have emptyShadow : lowerShadowFinset r (∅ : Finset (Monomial v D)) = ∅ := by
    ext w
    simp [mem_lowerShadowFinset,lowerShadow]
  simp [shadowSize,empty,emptyShadow]

theorem feasible_zero (d i n : ℕ) : Feasible d i n 0 := by
  simp [Feasible,zero_shadowSize]

theorem candidate_zero (d i j n : ℕ) : candidate (n+1) d i j n 0 = n := by
  simp [candidate,zero_shadowSize]

theorem exists_feasible_value (d i j n : ℕ) :
    ∃ s, ∃ M, Feasible d i n M ∧ candidate (n+1) d i j n M = s :=
  ⟨n,0,feasible_zero d i n,candidate_zero d i j n⟩

/-- The minimum in the left endpoint of equation (1), with the exact
original finite-prefix shadow counts. -/
def colexLower (d i j n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_feasible_value d i j n)

theorem colexLower_spec (d i j n : ℕ) :
    ∃ M, Feasible d i n M ∧ candidate (n+1) d i j n M = colexLower d i j n := by
  classical
  exact Nat.find_spec (exists_feasible_value d i j n)

theorem colexLower_le_candidate {d i j n M : ℕ} (feasible : Feasible d i n M) :
    colexLower d i j n ≤ candidate (n+1) d i j n M := by
  classical
  exact Nat.find_min' (exists_feasible_value d i j n) ⟨M,feasible,rfl⟩

theorem colexLower_isLeast (d i j n : ℕ) :
    IsLeast {s : ℕ | ∃ M, Feasible d i n M ∧ candidate (n+1) d i j n M = s}
      (colexLower d i j n) := by
  refine ⟨colexLower_spec d i j n,?_⟩
  rintro s ⟨M,feasible,rfl⟩
  exact colexLower_le_candidate feasible

theorem colexLower_le_n (d i j n : ℕ) : colexLower d i j n ≤ n :=
  (colexLower_le_candidate (j:=j) (feasible_zero d i n)).trans_eq (candidate_zero d i j n)

/-- The exact upper endpoint F_(i→j)(n). -/
def colexUpper (i j n : ℕ) : ℕ := iteratedRaise i (j-i) n

universe u

/-- A genuine polynomial apolar witness, retaining its original top
functional rather than only its numerical Hilbert entries. -/
structure ApolarWitness (K : Type u) [Field K] (d i j n s : ℕ) where
  alphabet : Type
  [finiteVariables : Finite alphabet]
  top : H alphabet K d →ₗ[K] K
  nonzero : top ≠ 0
  first : finrank K (grade top i) = n
  second : finrank K (grade top j) = s

/-- Actual graded Artinian Gorenstein data with the prescribed two
Hilbert entries; the perfect trace is part of the source model. -/
structure ProjectionWitness (K : Type u) [Field K] (d i j n s : ℕ) where
  carrier : Type u
  [ring : CommRing carrier]
  [algebra : Algebra K carrier]
  [dimensionFinite : FiniteDimensional K carrier]
  source : GradedSource K carrier d
  artinian : IsArtinianRing carrier
  grading : Nonempty (GradedAlgebra source.piece)
  aboveTop : source.piece (d+1) = ⊥
  first : finrank K (source.piece i) = n
  second : finrank K (source.piece j) = s

variable {K : Type u} [Field K]

/-- Every witnessed top form gives the actual finite-dimensional
standard graded Artinian quotient with the stated pairing. -/
def ApolarWitness.toProjection {d i j n s : ℕ} (W : ApolarWitness K d i j n s) :
    ProjectionWitness K d i j n s := by
  letI := W.finiteVariables
  let top := W.top
  letI : FiniteDimensional K (AlgebraOf top) := algebra_finite top
  exact
    { carrier := AlgebraOf top
      source := gradedSource top W.nonzero
      artinian := algebra_artinian top
      grading := ⟨standardGrading top⟩
      aboveTop := grade_above top (Nat.lt_succ_self d)
      first := W.first
      second := W.second }

/-- A value at or below n is realized by the exact tagged colex
construction, using the proved gap-free prefix walk. -/
theorem apolarWitness_le_n {d i j n s : ℕ}
    (good : ∀ a, 0 < a → a ≤ d → (a : K) ≠ 0)
    (iPos : 0 < i) (before : i < j) (half : 2*j ≤ d) (nPos : 0 < n)
    (lower : colexLower d i j n ≤ s) (sn : s ≤ n) :
    Nonempty (ApolarWitness K d i j n s) := by
  obtain ⟨N,Nfeasible,minimum⟩ := colexLower_spec d i j n
  have Nsmall : N ≤ n := by unfold Feasible at Nfeasible; omega
  have Nroom : N ≤ Fintype.card (Monomial (n+1) (d-i)) :=
    (Nsmall.trans (by omega : n ≤ (n+1)+1)).trans
      (letters_le_card_monomials (n+1) (by omega : 0 < d-i))
  have candidate_le := minimum.trans_le lower
  have cast : (candidate (n+1) d i j n N : ℤ) ≤ (s:ℤ) := by exact_mod_cast candidate_le
  rw [candidate_cast_eq_sub_drop Nfeasible] at cast
  have covered : (n:ℤ)-s ≤ drop (n+1) d i j N := by omega
  obtain ⟨M,ML,Mfeasible,Mvalue⟩ :=
    colex_prefix_realizes_intermediate before.le half Nroom Nfeasible sn covered
  let P := initialPrefix (n+1) (d-i) M
  let W := Fin (n-M-(lowerShadowFinset i P).card)
  let F : MvPolynomial (Vars (Fin (n+2)) P W) K := form d (paddedTerms P (i-1))
  let top := ordinaryTop d F
  obtain ⟨_,rankI,rankJ⟩ := colex_form_hilbert_pair (K:=K) (n+1) d i j n M
    iPos before half good (ML.trans Nroom) Mfeasible
  have first : finrank K (grade top i) = n := (grade_finrank top i).trans rankI
  have second : finrank K (grade top j) = s := (grade_finrank top j).trans (rankJ.trans Mvalue)
  exact ⟨⟨Vars (Fin (n+2)) P W,top,top_ne_zero_of_positive_grade top i (first.symm ▸ nPos),
    first,second⟩⟩

/-- A value at or above n is realized by the actual Cartesian-point
top functional on the chosen order ideal. -/
theorem apolarWitness_ge_n {d i j n s : ℕ}
    (good : ∀ a, 0 < a → a ≤ d → (a : K) ≠ 0)
    (iPos : 0 < i) (before : i < j) (half : 2*j ≤ d) (nPos : 0 < n)
    (ns : n ≤ s) (upper : s ≤ colexUpper i j n) :
    Nonempty (ApolarWitness K d i j n s) := by
  obtain ⟨U,closed,lowI,size,all⟩ := exists_upper_exponentSet iPos ns upper
  have allJ : ∀ a ∈ U, a.degree ≤ j := by
    intro a ha
    have b := all a ha
    rwa [Nat.add_sub_of_le before.le] at b
  let top := pointTop K U d
  have rank (r : ℕ) (rj : r ≤ j) : finrank K (grade top r) = (low U r).card :=
    pointQuotient_grade_finrank good U closed (by omega)
      (fun a ha => (allJ a ha).trans (by omega))
  have first := (rank i before.le).trans lowI
  have lowAll : low U j = U := Finset.filter_true_of_mem allJ
  have second : finrank K (grade top j) = s := by
    rw [rank j le_rfl,lowAll,size]
  exact ⟨⟨Option (Fin (n+1)),top,top_ne_zero_of_positive_grade top i (first.symm ▸ nPos),first,second⟩⟩

/-- The universal half of equation (1) for arbitrary original-field
graded sources. The same ordinary Macaulay hypothesis over the
closure supplies both bounds. -/
theorem source_entry_in_exact_interval {A : Type*} [CommRing A] [Algebra K A] [FiniteDimensional K A]
    (growth : MacaulayHilbertGrowth (AlgebraicClosure K)) {d i j : ℕ}
    (S : GradedSource K A d) (above : S.piece (d+1)=⊥)
    (iPos : 0 < i) (before : i < j) (half : 2*j ≤ d) (char : GoodCharacteristic K d) :
    let n := finrank K (S.piece i)
    colexLower d i j n ≤ finrank K (S.piece j) ∧ finrank K (S.piece j) ≤ colexUpper i j n := by
  intro n
  obtain ⟨M,_,feasible,lower⟩ :=
    exists_feasible_prefix_over_original_field growth S above iPos before half char
  refine ⟨(colexLower_le_candidate (show Feasible d i n M from feasible)).trans lower,?_⟩
  have upper := source_entry_le_iteratedRaise growth (extendSource (AlgebraicClosure K) S) iPos
    (j-i) (by omega)
  rw [Nat.add_sub_of_le before.le,extendSource_finrank,extendSource_finrank] at upper
  exact upper

/-- Exact equation (1): an actual standard graded Artinian Gorenstein
projection has the two prescribed entries if and only if s belongs
to the displayed closed integer interval. -/
theorem exact_two_entry_projection {d i j n s : ℕ}
    (growth : MacaulayHilbertGrowth (AlgebraicClosure K)) (char : GoodCharacteristic K d)
    (iPos : 0 < i) (before : i < j) (half : 2*j ≤ d) (nPos : 0 < n) :
    Nonempty (ProjectionWitness K d i j n s) ↔ colexLower d i j n ≤ s ∧ s ≤ colexUpper i j n := by
  constructor
  · rintro ⟨W⟩
    let _ := W.ring
    let _ := W.algebra
    let _ := W.dimensionFinite
    simpa only [W.first,W.second] using
      source_entry_in_exact_interval growth W.source W.aboveTop iPos before half char
  · rintro ⟨lower,upper⟩
    have realizable : Nonempty (ApolarWitness K d i j n s) := by
      by_cases below : s ≤ n
      · exact apolarWitness_le_n char.scalar_nonzero iPos before half nPos lower below
      · exact apolarWitness_ge_n char.scalar_nonzero iPos before half nPos (le_of_not_ge below) upper
    exact realizable.map ApolarWitness.toProjection

/-- The form-based realization has precisely the same interval, not
only a one-way implication into the source projection. -/
theorem exact_two_entry_apolar_projection {d i j n s : ℕ}
    (growth : MacaulayHilbertGrowth (AlgebraicClosure K)) (char : GoodCharacteristic K d)
    (iPos : 0 < i) (before : i < j) (half : 2*j ≤ d) (nPos : 0 < n) :
    Nonempty (ApolarWitness K d i j n s) ↔ colexLower d i j n ≤ s ∧ s ≤ colexUpper i j n := by
  constructor
  · intro witness
    exact (exact_two_entry_projection growth char iPos before half nPos).mp
      (witness.map ApolarWitness.toProjection)
  · rintro ⟨lower,upper⟩
    by_cases below : s ≤ n
    · exact apolarWitness_le_n char.scalar_nonzero iPos before half nPos lower below
    · exact apolarWitness_ge_n char.scalar_nonzero iPos before half nPos (le_of_not_ge below) upper

end

end KiwiLean.R401.GorensteinProjection
