import KiwiLean.R401.AdjacentDropMinimum
import KiwiLean.R401.GorensteinProjectionProved

/-!
# R401 equation (12): the exact cost of an adjacent drop

Necessity uses the actual pencil certificate after scalar extension.
Sufficiency uses the same q-th full-weight cutoff and the proved
Artinian apolar realization, not a supplied hypothetical algebra.
The theorem realizes every larger first entry with a drop exactly δ.
-/

namespace KiwiLean.R401.AdjacentDropProved

open Module ColexShadow Monomial ColexCompressionCapacity
open PencilNecessity PencilMacaulayReduction GradedScalarExtension FreeVariableHilbert
open AdjacentDropCutoff AdjacentDropMinimum LowerInterval GorensteinLowerEndpoint GorensteinProjection
open scoped BigOperators

noncomputable section

universe u
variable {K : Type u} [Field K]

/-- The expression in manuscript (12) at the actual least admissible q. -/
def leastCost {d i δ : ℕ} (half : 2*(i+1) ≤ d) (δ0 : 0 < δ) : ℕ :=
  profileCost (d-i) i (minimumQ (by omega : i+1 < d-i) δ0)

private theorem q_le_profileCost {D : ℕ} (Dpos : 0 < D) (i q : ℕ) :
    q ≤ profileCost D i q := by
  have room : q ≤ Fintype.card (Monomial q D) :=
    (Nat.le_succ q).trans (letters_le_card_monomials q Dpos)
  have top : ordinaryShadow D D q = q := by
    unfold ordinaryShadow
    rw [lowerShadowFinset_self _ (initialPrefix_lower _ _ _), card_initialPrefix room]
  have term : ordinaryShadow D D q ≤ ∑ l ∈ Finset.range (D+1), ordinaryShadow D l q :=
    Finset.single_le_sum (f := fun l => ordinaryShadow D l q)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self D))
  rw [top] at term
  exact term.trans (Nat.le_add_right _ _)

/-- Every actual original-field witness with an adjacent drop of at
least δ costs at least the exact two sums. -/
theorem leastCost_le_of_projectionWitness {d i n s δ : ℕ}
    (char : GoodCharacteristic K d) (iPos : 0 < i) (half : 2*(i+1) ≤ d) (δ0 : 0 < δ)
    (W : ProjectionWitness K d i (i+1) n s) (dropAtLeast : s+δ ≤ n) :
    leastCost half δ0 ≤ n := by
  let _ := W.ring
  let _ := W.algebra
  let _ := W.dimensionFinite
  let L := AlgebraicClosure K
  let T := extendSource L W.source
  have left : finrank L (T.piece i) = n := (extendSource_finrank L W.source i).trans W.first
  have right : finrank L (T.piece (i+1)) = s :=
    (extendSource_finrank L W.source (i+1)).trans W.second
  have strict : finrank L (T.piece (i+1)) < finrank L (T.piece i) := by
    rw [left, right]
    omega
  obtain ⟨C⟩ := exists_numerical_certificate_of_hilbertGrowth
    (MacaulaySupplier.ordinary_macaulay_hilbert_growth L)
    T (extendSource_aboveTop L W.source W.aboveTop) iPos (Nat.lt_succ_self i) half
    (extend_goodCharacteristic L char) strict
  rw [left, right] at C
  have lesser : δ ≤ n-s := by omega
  let cut : NumericalCertificate i (i+1) d n δ :=
    ⟨C.x, C.normalized, C.grows, C.cost, (Nat.add_le_add_right lesser _).trans C.gain⟩
  exact minimum_cost_le_of_certificate half δ0 cut

/-- At every n meeting the threshold, an actual graded Artinian
Gorenstein algebra realizes exactly (h_i,h_(i+1))=(n,n−δ). -/
theorem realized_adjacent_drop_of_cost {d i n δ : ℕ}
    (char : GoodCharacteristic K d) (iPos : 0 < i) (half : 2*(i+1) ≤ d) (δ0 : 0 < δ)
    (cost : leastCost half δ0 ≤ n) :
    δ ≤ n ∧ Nonempty (ProjectionWitness K d i (i+1) n (n-δ)) := by
  let D := d-i
  have before : i+1 < D := by dsimp [D]; omega
  have Dpos := (Nat.zero_le (i+1)).trans_lt before
  let q := minimumQ before δ0
  have qOK : Admissible D (i+1) δ q := (minimumQ_isLeast before δ0).1
  have qle : q ≤ n := (q_le_profileCost Dpos i q).trans cost
  have δle : δ ≤ n := (Nat.le_add_right _ _).trans (qOK.2.trans qle)
  have nPos : 0 < n := δ0.trans_le δle
  have room : q ≤ Fintype.card (Monomial n D) :=
    qle.trans ((Nat.le_succ n).trans (letters_le_card_monomials n Dpos))
  obtain ⟨M, _, exactCost, gain⟩ := adjacent_prefix_cost_gain half qOK.1 room
  let P := initialPrefix (n+1) D M
  let B := initialPrefix n D q
  have ordinary (l : ℕ) : (lowerShadowFinset l B).card = ordinaryShadow D l q :=
    (ordinaryShadow_eq_of_fits Dpos room).symm
  have feasible : Feasible d i n M := by
    change M + (lowerShadowFinset i P).card ≤ n
    calc
      _ = (∑ l ∈ Finset.range (D+1), (lowerShadowFinset l B).card) +
          (∑ l ∈ Finset.range (i+1), (lowerShadowFinset l B).card) := exactCost
      _ = profileCost D i q := by
        unfold profileCost
        exact congrArg₂ Nat.add (Finset.sum_congr rfl (fun l _ => ordinary l))
          (Finset.sum_congr rfl (fun l _ => ordinary l))
      _ ≤ n := cost
  have enough : (δ : ℤ) ≤ LowerInterval.drop (n+1) d i (i+1) M := by
    change (δ : ℤ) ≤ (M : ℤ) + (lowerShadowFinset i P).card -
          (lowerShadowFinset (i+1) P).card - (lowerShadowFinset (d-(i+1)) P).card
    rw [gain, ordinary]
    have h := qOK.2
    omega
  have candidateCast := candidate_cast_eq_sub_drop (j := i+1) feasible
  have candidateLe : candidate (n+1) d i (i+1) n M ≤ n-δ := by omega
  have low : colexLower d i (i+1) n ≤ n-δ :=
    (colexLower_le_candidate (j := i+1) feasible).trans candidateLe
  obtain ⟨A⟩ := apolarWitness_le_n (K := K) char.scalar_nonzero iPos (Nat.lt_succ_self i)
    half nPos low (Nat.sub_le n δ)
  exact ⟨δle, ⟨A.toProjection⟩⟩

/-- The full exact adjacent-drop threshold, not just a lower estimate.
This permits fixing one entry and placing a lower limit on the drop,
not imposing any conditions on the other Hilbert entries. -/
theorem permits_adjacent_drop_iff {d i n δ : ℕ}
    (char : GoodCharacteristic K d) (iPos : 0 < i) (half : 2*(i+1) ≤ d) (δ0 : 0 < δ) :
    (∃ s, s+δ ≤ n ∧ Nonempty (ProjectionWitness K d i (i+1) n s)) ↔
      leastCost half δ0 ≤ n := by
  constructor
  · rintro ⟨s, gap, ⟨W⟩⟩
    exact leastCost_le_of_projectionWitness char iPos half δ0 W gap
  · intro cost
    obtain ⟨δle, W⟩ := realized_adjacent_drop_of_cost char iPos half δ0 cost
    exact ⟨n-δ, (Nat.sub_add_cancel δle).le, W⟩

theorem leastCost_isLeast {d i δ : ℕ}
    (char : GoodCharacteristic K d) (iPos : 0 < i) (half : 2*(i+1) ≤ d) (δ0 : 0 < δ) :
    IsLeast {n : ℕ | ∃ s, s+δ ≤ n ∧ Nonempty (ProjectionWitness K d i (i+1) n s)}
      (leastCost half δ0) := by
  refine ⟨(permits_adjacent_drop_iff char iPos half δ0).mpr le_rfl, ?_⟩
  intro n admissible
  exact (permits_adjacent_drop_iff char iPos half δ0).mp admissible

end

end KiwiLean.R401.AdjacentDropProved

#print axioms KiwiLean.R401.AdjacentDropProved.permits_adjacent_drop_iff
#print axioms KiwiLean.R401.AdjacentDropProved.leastCost_isLeast
