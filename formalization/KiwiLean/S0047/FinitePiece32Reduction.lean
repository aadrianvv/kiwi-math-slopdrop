import KiwiLean.S0047.FiniteThirty
import KiwiLean.S0047.FiniteSevenPeak
import KiwiLean.S0047.FinitePiece32Predicate
import KiwiLean.S0047.FiniteOff24
import KiwiLean.S0047.FiniteTwistResidual

namespace KiwiLean.S0047.FiniteCore.ThirtyTwo
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram Shape Seven Twist ColumnLR ShortTail
set_option maxHeartbeats 0
set_option maxRecDepth 35000

open Finset

theorem rank2_sound {x y : ℕ} {l : List ℕ} (ok : rank2 x y l = true) :
    Rank (table32.useAt x).ds 2 x y l := by
  match l with
  | [] | [_] => contradiction
  | z::u::zs =>
    intro t ht
    rw [rank2,List.all_eq_true] at ok
    have H := of_decide_eq_true (ok t ht)
    change _ ≤ min t (x-slimA x)+min t (y-slimB x)+
      ∑ j : Fin (zs.length+2), min t ((z::u::zs).get j-slimShort 2 j)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    have notlow (i : ℕ) : ¬ i+1+1 < 2 := by omega
    have two (i : ℕ) : 1 % (i + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    simp [notlow,two,slimShort]
    have tail : (∑j : Fin zs.length,min t (zs.get j)) = (zs.map (min t)).sum := by
      rw [←List.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map zs (min t))
    omega

def Compact : Prop :=
  ∀ c ∈ closeColumns, Both (rowsShape (finiteSourceRows 22)) (columnShape c)

attribute [local irreducible] finiteSource signedMultiplicity in
theorem listed_sound (base : Compact) {μ : YoungDiagram} {k : ℕ} (H : Listed μ.rowLens k) :
    Both (finiteSource 22) μ := by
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
theorem route_sound {μ : YoungDiagram} {k : ℕ} (t : Tableau 32 μ) (H : Route μ.rowLens k) :
    Both (finiteSource 22) μ := by
  obtain ⟨le,size,fit⟩ := H
  have mem : routeTable32[k]! ∈ routeTable32 := by
    rw [getElem!_pos routeTable32 k le]
    exact List.getElem_mem _
  exact routed_of_base (k:=14) (i:=22) (fun j lo _ hi _ => base24 j lo hi) t
    (routeTable32_valid _ mem) (by change 22 ≤ _;omega) (pattern_removable fit)

def Covered : Prop := ∀ x y : ℕ, 2 ≤ x → x ≤ 14 → y ≤ x → 0 < y → x ≤ max 2 y+1 →
    ∃ hs, checked x y hs = true

attribute [local irreducible] finiteSource signedMultiplicity in
theorem realize_32 {μ : YoungDiagram} (t : Tableau 32 μ) (H : Covered) (base : Compact)
    (height : 7 ≤ μ.colLen 0) (wide : 2 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ max 2 (μ.rowLen 1)+1) :
    Both (finiteSource 22) μ := by
  have area : μ.card = 32 := by simpa using (Fintype.card_congr t).symm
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

  · apply Scheme.signed valid32 area height wide
    rw [rows]
    right
    right
    have eq : (table32.useAt (μ.rowLen 0)).extra.sum = 2 := by
      unfold Scheme.useAt
      split <;>rfl
    rw [eq]
    exact rank2_sound hit
  split at hit
  · have P := of_decide_eq_true hit
    rw [←rows] at P
    exact route_sound t P
  have P := of_decide_eq_true hit
  rw [←rows] at P
  exact listed_sound base P

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_32 (H : Covered) (base : Compact) {μ : YoungDiagram} (t : Tableau 32 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) (bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 16) :
    Both (finiteSource 22) μ := by
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 16 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 16 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 16 (by decide) (by decide) t five bound
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows 16 (by decide) (by decide) t six bound
  have h : 7 ≤ μ.colLen 0 := by omega

  rw [show stripGap 16 = 2 by decide +kernel] at bound
  have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
  have m := μ.rowLen_anti 0 2 (by decide)
  exact realize_32 t H base h (by unfold ExteriorRequired at req;omega) (by omega)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem optimal_of_coverage (H : Covered) (base : Compact) (a : Tableau 32 (finiteSource 22)) :
    OptimalSplitSource a := by
  refine strip_step 16 ?_ ?_ a
  · rw [show stripDonor 16 = 20 by decide +kernel]
    exact Seven.degree_30_optimal _
  intro b μ t req height bound
  have R := narrow_32 H base t req height bound
  exact ⟨(R true).2 _ _ t,(R false).2 _ _ t⟩

#print axioms optimal_of_coverage
end
end KiwiLean.S0047.FiniteCore.ThirtyTwo
