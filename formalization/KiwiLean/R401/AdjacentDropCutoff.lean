module

public import KiwiLean.R401.ColexCompression

@[expose] public section

/-!
# R401 §7: the exact adjacent colex profile at a full-weight cutoff

The q-th degree-D monomial in the alphabet without y determines an
actual finite prefix in the alphabet with y. Its weight-l slice is
exactly the degree-l shadow of the ordinary q-term prefix. This gives
the exact cost and gain for adjacent degrees, before minimizing over q.
-/

namespace KiwiLean.R401.AdjacentDropCutoff

open ColexShadow Monomial WeightedColexSlices ColexCompression ColexCompressionCapacity
open scoped BigOperators

noncomputable section

variable {v D : ℕ}

/-- At a cutoff with no y factors, every lower weight slice is a
shadow in the original unshifted colex alphabet. -/
theorem weightCount_at_top_cutoff (u : Monomial v D) {l : ℕ} (lD : l ≤ D) :
    weightCount (cutoffPrefix (weightTerm le_rfl u)) l =
      (lowerShadowFinset l (cutoffPrefix u)).card := by
  apply weightCount_eq_of_mem_weightTerm lD
  intro w
  have enough : D ≤ (weightTerm le_rfl u).weight := (weightTerm_weight le_rfl u).ge
  rw [mem_cutoffPrefix,
    low_weight_le_iff_shadow lD le_rfl (weightTerm le_rfl u) enough,
    unshiftTop_weightTerm, mem_lowerShadowFinset]
  constructor
  · rintro ⟨t,ht,divides⟩
    exact ⟨t, mem_cutoffPrefix.mpr (Set.mem_Iic.mp ht), divides⟩
  · rintro ⟨t,ht,divides⟩
    exact ⟨t, Set.mem_Iic.mpr (mem_cutoffPrefix.mp ht), divides⟩

/-- The cutoff produces the actual cumulative shadow sizes, with a
single prefix that works for every r. -/
theorem shadow_at_top_cutoff (u : Monomial v D) {r : ℕ} (rD : r ≤ D) :
    (lowerShadowFinset r (cutoffPrefix (weightTerm le_rfl u))).card =
      ∑ l ∈ Finset.range (r+1), (lowerShadowFinset l (cutoffPrefix u)).card := by
  let T : Monomial (v+1) D := weightTerm le_rfl u
  have lower : IsLowerSet (↑(cutoffPrefix T) : Set (Monomial (v+1) D)) :=
    initialPrefix_lower _ _ _
  rw [shadow_card_eq_sum_weight_counts rD (cutoffPrefix T) lower]
  apply Finset.sum_congr rfl
  intro l ml
  exact weightCount_at_top_cutoff u ((Nat.lt_succ_iff.mp (Finset.mem_range.mp ml)).trans rD)

/-- Given q ordinary degree-D terms, choose their actual q-th term
and insert y only in the lower-weight strata. The resulting prefix's
shadow of any degree r is the cumulative sum of the ordinary shadows. -/
theorem exists_prefix_with_cumulative_shadows {q : ℕ}
    (positive : 0 < q) (room : q ≤ Fintype.card (Monomial v D)) :
    ∃ M, M ≤ Fintype.card (Monomial (v+1) D) ∧
      ∀ r ≤ D, (lowerShadowFinset r (initialPrefix (v+1) D M)).card =
        ∑ l ∈ Finset.range (r+1), (lowerShadowFinset l (initialPrefix v D q)).card := by
  let u : Monomial v D := enumeration v D ⟨q-1, by omega⟩
  let T : Monomial (v+1) D := weightTerm le_rfl u
  have hpos : position u = q-1 := by
    change (((enumeration v D).symm (enumeration v D ⟨q-1, _⟩)).val) = _
    rw [OrderIso.symm_apply_apply]
  have cutoff : cutoffPrefix u = initialPrefix v D q := by
    unfold cutoffPrefix
    rw [hpos, Nat.sub_add_cancel positive]
  refine ⟨position T+1, ((enumeration (v+1) D).symm T).isLt, ?_⟩
  intro r rD
  rw [← cutoff]
  exact shadow_at_top_cutoff u rD

/-- The degree-(i+1) drop is exactly q minus its corresponding
ordinary shadow. The cost is the two summed shadows appearing in (12). -/
theorem adjacent_prefix_cost_gain {d i q : ℕ} (half : 2*(i+1) ≤ d)
    (positive : 0 < q) (room : q ≤ Fintype.card (Monomial v (d-i))) :
    ∃ M, M ≤ Fintype.card (Monomial (v+1) (d-i)) ∧
      let B := initialPrefix v (d-i) q
      let P := initialPrefix (v+1) (d-i) M
      M + (lowerShadowFinset i P).card =
          (∑ l ∈ Finset.range (d-i+1), (lowerShadowFinset l B).card) +
            (∑ l ∈ Finset.range (i+1), (lowerShadowFinset l B).card) ∧
      (M : ℤ) + (lowerShadowFinset i P).card -
          (lowerShadowFinset (i+1) P).card - (lowerShadowFinset (d-(i+1)) P).card =
            (q : ℤ) - (lowerShadowFinset (i+1) B).card := by
  obtain ⟨M, Mroom, profile⟩ := exists_prefix_with_cumulative_shadows positive room
  let D := d-i
  let B := initialPrefix v D q
  let P := initialPrefix (v+1) D M
  let b := fun l => (lowerShadowFinset l B).card
  let C := fun r => ∑ l ∈ Finset.range (r+1), b l
  have shape (r : ℕ) (bound : r ≤ D) : (lowerShadowFinset r P).card = C r := profile r bound
  have top : M = C D := by
    have eq := shape D le_rfl
    rw [lowerShadowFinset_self P (initialPrefix_lower _ _ _), card_initialPrefix Mroom] at eq
    exact eq
  have topOrdinary : b D = q := by
    change (lowerShadowFinset D B).card = q
    rw [lowerShadowFinset_self B (initialPrefix_lower _ _ _),card_initialPrefix room]
  have atI := shape i (by dsimp [D]; omega)
  have atJ := shape (i+1) (by dsimp [D]; omega)
  have atComplement := shape (d-(i+1)) (by dsimp [D]; omega)
  have stepI : C (i+1) = C i + b (i+1) := Finset.sum_range_succ b (i+1)
  have stepTop : C D = C (d-(i+1)) + b D := by
    have eq : D = d-(i+1)+1 := by dsimp [D]; omega
    rw [eq]
    exact Finset.sum_range_succ b (d-(i+1)+1)
  refine ⟨M,Mroom,?_⟩
  change M + (lowerShadowFinset i P).card = C D + C i ∧
    (M : ℤ) + (lowerShadowFinset i P).card - (lowerShadowFinset (i+1) P).card -
      (lowerShadowFinset (d-(i+1)) P).card = (q : ℤ) - b (i+1)
  rw [atI, atJ, atComplement]
  constructor
  · rw [top]
  · omega

end

end KiwiLean.R401.AdjacentDropCutoff
