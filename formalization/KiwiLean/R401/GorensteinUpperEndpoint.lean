module

public import KiwiLean.R401.CartesianUpperInterval
public import KiwiLean.R401.FreeVariableHilbert

@[expose] public section

/-!
# R401 §6: sharp and simultaneous upper endpoints

No trimming is needed to attain the simultaneous upper endpoints:
the degree-r shadow of the full degree-j lift of the degree-i prefix
is its full degree-r lift. Thus the very same Cartesian point
algebra attains the iterated Macaulay value in every degree from i
through j. Choosing j = floor(d/2) gives all the source upper endpoints.

Conversely, ordinary Macaulay bounds any graded source. To use the
precisely named external theorem, take the original complementary
pieces as the closed inverse system and use perfect trace symmetry
to read its dimensions back in the stated degrees.
-/

namespace KiwiLean.R401.GorensteinUpperEndpoint

open scoped BigOperators
open Module
open ColexShadow Monomial ColexCompressionCapacity
open CartesianNewton CartesianNewtonRank CartesianApolar CartesianColex ApolarAlgebra
open PencilCost PencilNecessity PencilMacaulayReduction FreeVariableHilbert

noncomputable section

variable {K : Type*} [Field K]

/-- One fixed untrimmed order ideal has the maximum possible
intermediate counts at every retained degree. -/
theorem exists_untrimmed_upper_exponentSet {i j n : ℕ} (iPos : 0 < i) (ij : i ≤ j) :
    ∃ U : Finset (CartesianNewton.Exponent (Fin (n+1))), DownwardClosed U ∧
      (∀ a ∈ U, a.degree ≤ j) ∧
      ∀ r, i≤r → r≤j → (low U r).card = iteratedRaise i (r-i) n := by
  classical
  have fit : n ≤ Fintype.card (Monomial (n+1) i) :=
    (by omega : n ≤ (n+1)+1).trans (letters_le_card_monomials (n+1) iPos)
  let B := initialPrefix (n+1) i n
  let P := liftedBlocks ij B
  let U := exponentSet P
  have lowerB : IsLowerSet (B : Set (Monomial (n+1) i)) := initialPrefix_lower _ _ _
  have lowerP : IsLowerSet (P : Set (Monomial (n+1) j)) := liftedBlocks_lower ij lowerB
  refine ⟨U,exponentSet_downward P lowerP,?_,?_⟩
  · intro a ha
    obtain ⟨T,_,rfl⟩ := Finset.mem_map.mp ha
    change (dehomExponent T).degree ≤ _
    rw [dehomExponent_degree]
    simpa only [weight,Fintype.card_fin] using
      (Finset.card_le_univ (Finset.univ.filter (fun i => T.factor i ≠ 0)))
  · intro r ir rj
    have factor : P = liftedBlocks rj (liftedBlocks ir B) := (liftedBlocks_trans ir rj B).symm
    calc
      (low U r).card = (lowerShadowFinset r P).card := low_exponentSet_card rj P lowerP
      _ = (liftedBlocks ir B).card := by
        rw [factor,shadow_liftedBlocks_eq rj (liftedBlocks_lower ir lowerB)]
      _ = iteratedRaise i (r-i) n := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ir
        rw [Nat.add_sub_cancel_left]
        change blockCapacity (v:=n+1) (Nat.le_add_right i k) n = _
        exact blockCapacity_eq_iteratedRaise i k n iPos fit

/-- One actual apolar Artinian quotient realizes all the upper
endpoints at once through any chosen index j in the first half. -/
theorem realized_simultaneous_upper {d i j n : ℕ}
    (good : ∀ a, 0<a → a≤d → (a : K) ≠ 0)
    (iPos : 0 < i) (ij : i ≤ j) (half : 2*j ≤ d) (nPos : 0 < n) :
    ∃ U : Finset (CartesianNewton.Exponent (Fin (n+1))),
      let top := pointTop K U d
      IsArtinianRing (AlgebraOf top) ∧ Nonempty (GradedAlgebra (grade top)) ∧
        ∃ S : GradedSource K (AlgebraOf top) d, S.piece (d+1) = ⊥ ∧
          ∀ r, i ≤ r → r ≤ j → finrank K (S.piece r) = iteratedRaise i (r-i) n := by
  obtain ⟨U,closed,all,counts⟩ := exists_untrimmed_upper_exponentSet iPos ij
  have initial : (low U i).card = n := by
    simpa only [Nat.sub_self,iteratedRaise] using counts i le_rfl ij
  have retained : n ≤ U.card :=
    initial.symm.trans_le (Finset.card_filter_le U (fun a => a.degree ≤ i))
  have nonempty : U.Nonempty := Finset.card_pos.mp (nPos.trans_le retained)
  obtain ⟨art,graded,S,above,ranks⟩ :=
    realized_cartesian_hilbert_function good U closed nonempty half all
  exact ⟨U,art,graded,S,above,fun r ir rj => (ranks r rj).trans (counts r ir rj)⟩

section UpperBound

variable {A : Type*} [CommRing A] [Algebra K A] [FiniteDimensional K A]

/-- Symmetry holds at the source interface itself, not just for the
explicit Cartesian quotients. Use perfectness in both directions. -/
theorem source_piece_symmetry {d r : ℕ} (S : GradedSource K A d) (within : r ≤ d) :
    finrank K (S.piece (d-r)) = finrank K (S.piece r) := by
  have oneSide (a : ℕ) (ha : a ≤ d) :
      finrank K (S.piece a) ≤ finrank K (S.piece (d-a)) := by
    let f := (traceDual (S.piece (d-a)) S.trace).domRestrict (S.piece a)
    have inj : Function.Injective f := by
      intro u v same
      exact Subtype.ext (S.perfect a ha u.property v.property same)
    have bound := LinearMap.finrank_le_finrank_of_injective inj
    change finrank K (S.piece a) ≤ finrank K (Module.Dual K (S.piece (d-a))) at bound
    rwa [Subspace.dual_finrank_eq] at bound
  refine le_antisymm ?_ (oneSide r within)
  have other := oneSide (d-r) (Nat.sub_le _ _)
  rwa [show d-(d-r)=r by omega] at other

/-- The full inverse system consisting of the complementary grades of
the same source, with zero pieces past the socle. -/
def fullSlices {d : ℕ} (S : GradedSource K A d) (r : ℕ) : Submodule K A :=
  if r≤d then S.piece (d-r) else ⊥

omit [FiniteDimensional K A] in
theorem fullSlices_closed {d : ℕ} (S : GradedSource K A d) : ClosedSlices S (fullSlices S) := by
  constructor
  · intro l
    by_cases inside : l≤d
    · rw [fullSlices,ite_eq_left inside]
    · rw [fullSlices,ite_eq_right inside]
      exact bot_le
  · intro l beyond
    rw [fullSlices,ite_eq_right (not_le_of_gt beyond)]
  · intro l
    by_cases inside : l+1≤d
    · have lD : l≤d := by omega
      rw [fullSlices,ite_eq_left inside,fullSlices,ite_eq_left lD]
      have degree : 1+(d-(l+1))=d-l := by omega
      simpa only [degree] using S.piece_mul 1 (d-(l+1))
    · rw [fullSlices,ite_eq_right inside,Submodule.mul_bot]
      exact bot_le

/-- Adjacent growth of the actual source under the exact external
Macaulay premise. No appeal to the new realization is used. -/
theorem source_entry_raises (growth : MacaulayHilbertGrowth K) {d : ℕ}
    (S : GradedSource K A d) {r : ℕ} (positive : 0 < r) (inside : r+1≤d) :
    finrank K (S.piece (r+1)) ≤ macaulayRaise r (finrank K (S.piece r)) := by
  have raised := inverseSystemMacaulay_of_hilbertGrowth growth S (fullSlices S)
    (fullSlices_closed S) false r positive
  change finrank K (fullSlices S (r+1)) ≤ macaulayRaise r (finrank K (fullSlices S r)) at raised
  rw [fullSlices,ite_eq_left inside,fullSlices,ite_eq_left (by omega : r≤d),
    source_piece_symmetry S inside,source_piece_symmetry S (by omega : r≤d)] at raised
  exact raised

/-- The universal upper bound for the same exact iterated operation
whose all endpoints are attained by the actual Cartesian algebra. -/
theorem source_entry_le_iteratedRaise (growth : MacaulayHilbertGrowth K) {d i : ℕ}
    (S : GradedSource K A d) (iPos : 0 < i) (steps : ℕ) (inside : i+steps≤d) :
    finrank K (S.piece (i+steps)) ≤ iteratedRaise i steps (finrank K (S.piece i)) := by
  induction steps with
  | zero => simp [iteratedRaise]
  | succ k ih =>
    rw [iteratedRaise]
    have positive : 0 < i+k := iPos.trans_le (Nat.le_add_right i k)
    exact (source_entry_raises growth S positive inside).trans
      (macaulayRaise_monotone positive (ih (by omega)))

end UpperBound

end

end KiwiLean.R401.GorensteinUpperEndpoint
