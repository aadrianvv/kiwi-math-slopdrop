module

public import KiwiLean.R401.TailCommonMaximum
public import KiwiLean.R401.ColexNecessityOverClosure
public import KiwiLean.R401.ColexArtinianRealization

@[expose] public section

/-!
# R401 §6: one actual algebra attains all lower endpoints

The feasible colex lengths form a finite initial interval. The
common-tail maximum picks one length that optimizes the signed
drop simultaneously for every intermediate j. Its coefficient-one
tagged apolar *form is the same for all j*; the exact rank theorem
then gives the single graded Artinian quotient with all lower
entries. The separately checked necessity over the algebraic
closure proves optimality among arbitrary original-field sources,
assuming only the named ordinary Macaulay growth there.
-/

namespace KiwiLean.R401.GorensteinLowerEndpoint

open Module MvPolynomial ColexShadow Monomial ColexCompressionCapacity
open LowerInterval TailCommonMaximum
open ApolarAlgebra TaggedApolarForm TaggedApolarRank TaggedTraceShape PencilNecessity
open FreeVariableHilbert ColexNecessityOverClosure

noncomputable section

/-- The exact colex expression in the lower endpoint of (1). -/
def candidate (v d i j n M : ℕ) : ℕ :=
  shadowSize v (d-i) j M + shadowSize v (d-i) (d-j) M +
    (n-M-shadowSize v (d-i) i M)

theorem candidate_cast_eq_sub_drop {v d i j n M : ℕ}
    (feasible : M+shadowSize v (d-i) i M ≤ n) :
    (candidate v d i j n M : ℤ) = (n:ℤ)-drop v d i j M := by
  unfold candidate drop
  omega

private theorem shadowSize_monotone {v D r : ℕ} : Monotone (shadowSize v D r) := by
  intro a b ab
  apply Finset.card_le_card
  intro p hp
  obtain ⟨w,hwin,hdiv⟩ := (mem_lowerShadowFinset _ _).mp hp
  exact (mem_lowerShadowFinset _ _).mpr
    ⟨w,(mem_initialPrefix _).mpr (((mem_initialPrefix _).mp hwin).trans_le ab),hdiv⟩

/-- A single feasible length minimizes the exact lower-endpoint
expression simultaneously for every admissible second degree. -/
theorem exists_common_feasible_minimizer {d i n : ℕ} (enough : 2*(i+1) ≤ d) :
    ∃ M, M ≤ Fintype.card (Monomial (n+1) (d-i)) ∧
      M+shadowSize (n+1) (d-i) i M ≤ n ∧
      ∀ N, N+shadowSize (n+1) (d-i) i N ≤ n →
        ∀ j, i ≤ j → 2*j ≤ d →
          candidate (n+1) d i j n M ≤ candidate (n+1) d i j n N := by
  classical
  let feasible := (Finset.range (n+1)).filter
    (fun M => M+shadowSize (n+1) (d-i) i M ≤ n)
  have memFeasible (M : ℕ) :
      M ∈ feasible ↔ M+shadowSize (n+1) (d-i) i M ≤ n := by
    change (_ ∈ (Finset.range (n+1)).filter _) ↔ _
    rw [Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun h => ⟨by omega,h⟩⟩
  have zero : 0 ∈ feasible := by
    apply (memFeasible _).mpr
    have empty : initialPrefix (n+1) (d-i) 0 = ∅ := by ext w; simp
    have shadowEmpty : lowerShadowFinset i (∅ : Finset (Monomial (n+1) (d-i))) = ∅ := by
      ext w
      simp [mem_lowerShadowFinset,lowerShadow]
    simp [shadowSize,empty,shadowEmpty]
  obtain ⟨L,Lmem,maximal⟩ := Finset.exists_max_image feasible id ⟨0,zero⟩
  have Lfeasible := (memFeasible L).mp Lmem
  have Lsize : L≤n := by omega
  have room := Lsize.trans
    ((by omega : n ≤ (n+1)+1).trans (letters_le_card_monomials (n+1) (by omega : 0 < d-i)))
  obtain ⟨M,ML,optimal⟩ := exists_common_max_prefix (v:=n) (d:=d) (i:=i) room
  have Mfeasible : M+shadowSize (n+1) (d-i) i M ≤ n :=
    (Nat.add_le_add ML (shadowSize_monotone ML)).trans Lfeasible
  refine ⟨M,ML.trans room,Mfeasible,?_⟩
  intro N Nfeasible j ij half
  have NL : N≤L := maximal N ((memFeasible N).mpr Nfeasible)
  have h := optimal N NL j ij half
  have cast : (candidate (n+1) d i j n M : ℤ) ≤ candidate (n+1) d i j n N := by
    rw [candidate_cast_eq_sub_drop Mfeasible,candidate_cast_eq_sub_drop Nfeasible]
    omega
  exact_mod_cast cast

variable {K : Type*} [Field K]

/-- One actual coefficient-one apolar quotient achieves all lower
endpoints and realizes the minimum against every feasible colex
length. The witness algebra, prefix and trace do not depend on j. -/
theorem realized_simultaneous_lower {d i n : ℕ}
    (good : ∀ a, 0 < a → a ≤ d → (a : K) ≠ 0)
    (iPos : 0 < i) (enough : 2*(i+1) ≤ d) (nPos : 0 < n) :
    ∃ M,
      M+shadowSize (n+1) (d-i) i M ≤ n ∧
      (∀ N, N+shadowSize (n+1) (d-i) i N ≤ n →
        ∀ j, i ≤ j → 2*j ≤ d →
          candidate (n+1) d i j n M ≤ candidate (n+1) d i j n N) ∧
      let P := initialPrefix (n+1) (d-i) M
      let W := Fin (n-M-(lowerShadowFinset i P).card)
      let F : MvPolynomial (Vars (Fin (n+2)) P W) K := form d (paddedTerms P (i-1))
      let top := ordinaryTop d F
      IsArtinianRing (AlgebraOf top) ∧ Nonempty (GradedAlgebra (grade top)) ∧
        ∃ S : GradedSource K (AlgebraOf top) d,
          S.piece (d+1)=⊥ ∧ finrank K (S.piece i)=n ∧
          ∀ j, i < j → 2*j ≤ d → finrank K (S.piece j)=candidate (n+1) d i j n M := by
  obtain ⟨M,room,feasible,optimal⟩ := exists_common_feasible_minimizer (n:=n) enough
  let P := initialPrefix (n+1) (d-i) M
  let W := Fin (n-M-(lowerShadowFinset i P).card)
  let F : MvPolynomial (Vars (Fin (n+2)) P W) K := form d (paddedTerms P (i-1))
  let top := ordinaryTop d F
  have pair (j : ℕ) (before : i < j) (half : 2*j ≤ d) :
      finrank K (grade top i)=n ∧ finrank K (grade top j)=candidate (n+1) d i j n M := by
    obtain ⟨_,rankI,rankJ⟩ := colex_form_hilbert_pair (K:=K) (n+1) d i j n M
      iPos before half good room feasible
    rw [grade_finrank,grade_finrank]
    exact ⟨rankI,rankJ⟩
  have iRank := (pair (i+1) (Nat.lt_succ_self i) enough).1
  have topNonzero := top_ne_zero_of_positive_grade top i (iRank.symm ▸ nPos)
  refine ⟨M,feasible,optimal,algebra_artinian top,⟨standardGrading top⟩,gradedSource top topNonzero,?_⟩
  exact ⟨grade_above top (Nat.lt_succ_self d),iRank,fun j ij half => (pair j ij half).2⟩

/-- The common minimum is also a lower bound for any actual original
field source with h_i=n, not just for colex candidates. Ordinary
Macaulay growth over K's algebraic closure is the explicit input. -/
theorem common_minimizer_bounds_source {A : Type*} [CommRing A] [Algebra K A] [FiniteDimensional K A]
    (growth : MacaulayHilbertGrowth (AlgebraicClosure K)) {d i n M : ℕ}
    (S : GradedSource K A d) (aboveTop : S.piece (d+1)=⊥) (entryI : finrank K (S.piece i)=n)
    (iPos : 0 < i) (char : GoodCharacteristic K d)
    (optimal : ∀ N, N+shadowSize (n+1) (d-i) i N ≤ n →
      ∀ j, i ≤ j → 2*j ≤ d →
        candidate (n+1) d i j n M ≤ candidate (n+1) d i j n N) :
    ∀ j, i < j → 2*j ≤ d → candidate (n+1) d i j n M ≤ finrank K (S.piece j) := by
  intro j before half
  have bound := exists_feasible_prefix_over_original_field growth S aboveTop iPos before half char
  dsimp only at bound
  rw [entryI] at bound
  obtain ⟨N,_,feasible,leSource⟩ := bound
  exact (optimal N feasible j before.le half).trans leSource

end

end KiwiLean.R401.GorensteinLowerEndpoint
