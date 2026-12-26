import KiwiLean.S0047.NativePair21Total
import KiwiLean.S0047.Finite26DirectAgrees
import KiwiLean.S0047.FiniteShortNumerator

/-! Lift the 792 checked degree-21 arithmetic rows directly to the ORIGINAL Specht modules.
No finite-degree donor induction, large-rectangle certificate or signed row hypotheses are used. -/
namespace KiwiLean.S0047.Middle21Rectangle
open OAI.Saxl YoungDiagram FiniteAtlas26
noncomputable section

private theorem short_eq : NativePair21.short=shorterEndpoint := by
  funext v c
  unfold NativePair21.short shorterEndpoint
  rw [Compact.direct_agrees]
  rfl

private theorem take_component (A : List (ℤ × ℤ)) (q : Bool) :
    (if q then A.sum.1 else A.sum.2) = (A.map (fun p => if q then p.1 else p.2)).sum := by
  induction A with
  | nil => cases q <;>rfl
  | cons p A ih =>
    rw [List.sum_cons,List.map_cons,List.sum_cons]
    rw [←ih]
    cases q <;>rfl

/-- The two recursive catalogues enumerate the same rows in the same order. -/
theorem portable_rows_agree (t n k : ℕ) : NativeWeights.rowsFuel t n k=rowsFuel t n k := by
  induction t generalizing n k with
  | zero=>cases n <;>rfl
  | succ t ih=>
    cases n with
    | zero=>rfl
    | succ n=>
      cases k with
      | zero=>rfl
      | succ k=>simp only [NativeWeights.rowsFuel,rowsFuel,ih]

private theorem same_sum (n : ℕ) (u v : List ℕ) (q : Bool) :
    ((NativeWeights.quickPartitionRows n n).map (fun c =>
      if q then (NativePair21.portableTwoSigns n u v c).1 else (NativePair21.portableTwoSigns n u v c).2)).sum =
      shortNumerator n u v q := by
  unfold shortNumerator
  rw [show NativeWeights.quickPartitionRows n n = quickPartitionRows n n from portable_rows_agree _ _ _]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  cases q <;> simp only [NativePair21.portableTwoSigns,short_eq,Bool.false_eq_true,ite_true,ite_false] <;> rfl

theorem exact_price (q : Bool) : shortNumerator 21 NativePair21.u NativePair21.v q =
    if q then 195473944748960317440000 else 197006673014111600640000 := by
  have H := take_component ((NativeWeights.quickPartitionRows 21 21).map
    (NativePair21.portableTwoSigns 21 NativePair21.u NativePair21.v)) q
  rw [NativePair21.native_full_pair,List.map_map] at H
  exact (H.trans (same_sum 21 NativePair21.u NativePair21.v q)).symm

private theorem pos_price (q : Bool) : 0 < shortNumerator 21 NativePair21.u NativePair21.v q := by
  rw [exact_price]
  cases q <;> decide

/-- The actual input- and output-shape row lists, for every choice of original tableaux. -/
theorem true_rectangle_two_signs {α μ : YoungDiagram} (a : Tableau 21 α) (t : Tableau 21 μ)
    (ha : α.rowLens=[8,6,4,2,1]) (ht : μ.rowLens=[3,3,3,3,3,3,3]) (q : Bool) :
    0 < signedMultiplicity a t q := by
  apply signedMultiplicity_pos_of_rowNumerator a t q shorterEndpoint (shorter_genuine a) (shorter_genuine t)
  rw [←short_numerator_eq,ha,ht]
  exact pos_price q

#print axioms true_rectangle_two_signs
end
end KiwiLean.S0047.Middle21Rectangle
