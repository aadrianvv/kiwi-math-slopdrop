import KiwiLean.S0047.FiniteSevenPeak
import KiwiLean.S0047.FinitePiece29Sound
import KiwiLean.S0047.FiniteOff24
import KiwiLean.S0047.FiniteTwistResidual

namespace KiwiLean.S0047.FiniteCore.TwentyNine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram Shape Seven Twist ColumnLR ShortTail
set_option maxHeartbeats 0
set_option maxRecDepth 35000

open Finset

def Compact : Prop :=
  ∀ c ∈ closeColumns, Both (rowsShape (finiteSourceRows 19)) (columnShape c)

attribute [local irreducible] finiteSource signedMultiplicity in
theorem listed_sound (base : Compact) {μ : YoungDiagram} {k : ℕ} (H : Listed μ.rowLens k) :
    Both (finiteSource 19) μ := by
  obtain ⟨le,peak,rows⟩ := H
  have E : columnShape (closeColumns[k]!) = μ := by
    apply YoungDiagram.equivListRowLens.injective
    apply Subtype.ext
    exact (profile_eq peak).trans rows
  rw [←E,←source_as_rows]
  apply base
  rw [getElem!_pos closeColumns k le]
  exact List.getElem_mem _


attribute [local irreducible] finiteSource signedMultiplicity in
theorem route_sound {μ : YoungDiagram} {k : ℕ} (t : Tableau 29 μ) (H : Route μ.rowLens k) :
    Both (finiteSource 19) μ := by
  obtain ⟨le,fit⟩ := H
  have mem : routeTable29[k]! ∈ routeTable29 := by
    rw [getElem!_pos routeTable29 k le]
    exact List.getElem_mem _
  have bound : ∀ w ∈ routeTable29, (19 : Fin 55).val ≤ 14 + w.sum := by decide +kernel
  exact routed_of_base (k:=14) (i:=19) (fun j lo _ hi _ => base24 j lo hi) t
    (routeTable29_valid _ mem) (bound _ mem) (pattern_removable fit)

def Covered : Prop := ∀ x y : ℕ, 2 ≤ x → x ≤ 14 → y ≤ x → 0 < y → x ≤ max 2 y+5 →
    ∃ hs, checked x y hs = true

attribute [local irreducible] finiteSource signedMultiplicity in
theorem realize_29 {μ : YoungDiagram} (t : Tableau 29 μ) (H : Covered) (base : Compact)
    (height : 7 ≤ μ.colLen 0) (wide : 2 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ max 2 (μ.rowLen 1)+5) :
    Both (finiteSource 19) μ := by
  have area : μ.card = 29 := by simpa using (Fintype.card_congr t).symm
  have small : μ.rowLen 0 ≤ 14 := by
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

  · apply Scheme.signed valid29 area height wide
    rw [rows]
    right
    right
    have eq : (table29.useAt (μ.rowLen 0)).extra.sum = 1 := by
      unfold Scheme.useAt
      split <;>rfl
    rw [eq]
    exact small_sound hit
  split at hit
  · exact rotated area height wide rows hit
  split at hit
  · exact TripleCap.transfer TripleCap.Degree29.cap1 area (List.Perm.of_eq rows) rfl (reserve_sound hit)
  split at hit
  · exact TripleCap.transfer TripleCap.Degree29.cap2 area (List.Perm.of_eq rows) rfl (reserve_sound hit)
  split at hit
  · have P := of_decide_eq_true hit
    rw [←rows] at P
    exact route_sound t P
  split at hit
  · have P := of_decide_eq_true hit
    rw [←rows] at P
    exact listed_sound base P
  exact TripleCap.transfer TripleCap.Degree29.cap5 area (List.Perm.of_eq rows) rfl (reserve_sound hit)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_29 (H : Covered) (base : Compact) {μ : YoungDiagram} (t : Tableau 29 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) (bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 13) :
    Both (finiteSource 19) μ := by
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 13 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 13 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 13 (by decide) (by decide) t five bound
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows 13 (by decide) (by decide) t six bound
  have h : 7 ≤ μ.colLen 0 := by omega

  rw [show stripGap 13 = 6 by decide +kernel] at bound
  have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
  have m := μ.rowLen_anti 0 2 (by decide)
  exact realize_29 t H base h (by unfold ExteriorRequired at req;omega) (by omega)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem optimal_of_coverage (H : Covered) (base : Compact) (a : Tableau 29 (finiteSource 19)) :
    OptimalSplitSource a := by
  refine strip_step 13 (base24 _ (by decide +kernel) (by decide +kernel) _) ?_ a
  intro b μ t req height bound
  have R := narrow_29 H base t req height bound
  exact ⟨(R true).2 _ _ t,(R false).2 _ _ t⟩

#print axioms optimal_of_coverage
end
end KiwiLean.S0047.FiniteCore.TwentyNine
