import KiwiLean.S0047.FiniteDonorSize
import KiwiLean.S0047.FiniteThirtyNine
import KiwiLean.S0047.FiniteThirty
import KiwiLean.S0047.FiniteTwentyEight
import KiwiLean.S0047.FiniteSevenPeak
import KiwiLean.S0047.FinitePiece43Sound
import KiwiLean.S0047.FiniteOff25
import KiwiLean.S0047.FiniteTwistResidual

namespace KiwiLean.S0047.FiniteCore.FortyThree
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram Shape Seven Twist ColumnLR ShortTail
set_option maxHeartbeats 0
set_option maxRecDepth 43000

open Finset

def Compact : Prop := ∀ t ∈ tiles, t.Valid

attribute [local irreducible] finiteSource signedMultiplicity in
theorem route_sound {μ : YoungDiagram} {k : ℕ} (t : Tableau 43 μ) (H : Route μ.rowLens k) :
    Both (finiteSource 33) μ := by
  obtain ⟨le,size,fit⟩ := H
  have mem : routeTable43[k]! ∈ routeTable43 := by
    rw [getElem!_pos routeTable43 k le]
    exact List.getElem_mem _
  apply routed_of_size (i:=33) t (routeTable43_valid _ mem) _ (pattern_removable fit)
  intro j lo gap
  change j.val + _ = 33 at gap
  rcases size with h | h | h
  · have eq : j = 20 := Fin.ext (by change j.val = 20;omega)
    subst j
    exact degree_30_optimal
  · have eq : j = 18 := Fin.ext (by change j.val = 18;omega)
    subst j
    exact degree_28_optimal
  exact base25 j lo (by omega)

def Covered : Prop := ∀ x y : ℕ, 2 ≤ x → x ≤ 20 → y ≤ x → 0 < y → x ≤ max 2 y+3 →
    ∃ hs, checked x y hs = true

attribute [local irreducible] finiteSource signedMultiplicity in
theorem realize_43 {μ : YoungDiagram} (t : Tableau 43 μ) (H : Covered) (base : Compact)
    (height : 7 ≤ μ.colLen 0) (wide : 2 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ max 2 (μ.rowLen 1)+3) :
    Both (finiteSource 33) μ := by
  have area : μ.card = 43 := by simpa using (Fintype.card_congr t).symm
  have small : μ.rowLen 0 ≤ 20 := by
    have M := rowPrefix_le_card μ 7
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at M
    have pos (j : ℕ) (hj : j ≤ 6) : 0 < μ.rowLen j :=
      mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : j < μ.colLen 0))
    have := pos 2 (by decide)
    have := pos 3 (by decide)
    have := pos 4 (by decide)
    have := pos 5 (by decide)
    have := pos 6 (by decide)
    omega
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ μ.colLen 0)
  let l := (List.range k).map (fun i => μ.rowLen (2+i))
  have rows : μ.rowLens = μ.rowLen 0::μ.rowLen 1::l := by
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    rfl
  have second := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 0))
  obtain ⟨hs,ok⟩ := H _ _ wide small (μ.rowLen_anti _ _ (by decide)) second thin
  obtain ⟨q,hit⟩ := scan_sound ok (suffix_mem area height rows)
  unfold pass at hit
  split at hit

  · apply Scheme.signed valid43 area height wide
    rw [rows]
    right
    right
    have eq : (table43.useAt (μ.rowLen 0)).extra.sum = 3 := by
      unfold Scheme.useAt
      split <;>rfl
    rw [eq]
    exact small_sound hit
  split at hit
  · exact rotated area height wide rows hit
  split at hit
  · have P := of_decide_eq_true hit
    obtain ⟨le,fit⟩ := P
    have mem : supplies[q.2.1]! ∈ supplies := by
      rw [getElem!_pos supplies q.2.1 le]
      exact List.getElem_mem _
    exact (stocked _ mem).transfer area rows fit
  split at hit
  · have P := of_decide_eq_true hit
    rw [←rows] at P
    exact route_sound t P
  rw [←rows] at hit
  rw [←source_as_rows]
  exact Pieces.Recipe.sound base hit

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_43 (H : Covered) (base : Compact) {μ : YoungDiagram} (t : Tableau 43 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) (bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 27) :
    Both (finiteSource 33) μ := by
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 27 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 27 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 27 (by decide) (by decide) t five bound
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows 27 (by decide) (by decide) t six bound
  have h : 7 ≤ μ.colLen 0 := by omega

  rw [show stripGap 27 = 4 by decide +kernel] at bound
  have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
  have m := μ.rowLen_anti 0 2 (by decide)
  exact realize_43 t H base h (by unfold ExteriorRequired at req;omega) (by omega)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem optimal_of_coverage (H : Covered) (base : Compact) (a : Tableau 43 (finiteSource 33)) :
    OptimalSplitSource a := by
  refine strip_step 27 (ThirtyNine.degree_39_optimal _) ?_ a
  intro b μ t req height bound
  have R := narrow_43 H base t req height bound
  exact ⟨(R true).2 _ _ t,(R false).2 _ _ t⟩

#print axioms optimal_of_coverage
end
end KiwiLean.S0047.FiniteCore.FortyThree
