import KiwiLean.S0047.FiniteSevenPeak
import KiwiLean.S0047.FinitePiece27Predicate
import KiwiLean.S0047.FiniteOff24
import KiwiLean.S0047.FiniteTwistResidual

namespace KiwiLean.S0047.FiniteCore.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram Shape Seven Twist ColumnLR ShortTail
set_option maxHeartbeats 0
set_option maxRecDepth 35000

open Finset

theorem rank3_sound {x y : ℕ} {l : List ℕ} (ok : rank3 x y l = true) :
    Rank (table27.useAt x).ds 3 x y l := by
  match l with
  | [] | [_] | [_,_] => contradiction
  | z::u::v::zs =>
    intro t ht
    rw [rank3,List.all_eq_true] at ok
    have H := of_decide_eq_true (ok t ht)
    change _ ≤ min t (x-slimA x)+min t (y-slimB x)+
      ∑ j : Fin (zs.length+3), min t ((z::u::v::zs).get j-slimShort 3 j)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    have notlow (i : ℕ) : ¬ i+1+1+1 < 3 := by omega
    have two (i : ℕ) : 2 % (i + 3) = 2 := Nat.mod_eq_of_lt (by omega)
    simp [notlow,two,slimShort]
    have tail : (∑j : Fin zs.length,min t (zs.get j)) = (zs.map (min t)).sum := by
      rw [←List.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map zs (min t))
    omega

def Compact : Prop :=
  ∀ c ∈ closeColumns, Both (rowsShape (finiteSourceRows 17)) (columnShape c)

attribute [local irreducible] finiteSource signedMultiplicity in
theorem listed_sound (base : Compact) {μ : YoungDiagram} {k : ℕ} (H : Listed μ.rowLens k) :
    Both (finiteSource 17) μ := by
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
theorem route_sound {μ : YoungDiagram} {k : ℕ} (t : Tableau 27 μ) (H : Route μ.rowLens k) :
    Both (finiteSource 17) μ := by
  obtain ⟨le,fit⟩ := H
  have mem : routeTable27[k]! ∈ routeTable27 := by
    rw [getElem!_pos routeTable27 k le]
    exact List.getElem_mem _
  have bound : ∀ w ∈ routeTable27, (17 : Fin 55).val ≤ 14 + w.sum := by decide +kernel
  exact routed_of_base (k:=14) (i:=17) (fun j lo _ hi _ => base24 j lo hi) t
    (routeTable27_valid _ mem) (bound _ mem) (pattern_removable fit)

def Edge : Prop :=
  ∀ {μ : YoungDiagram}, Tableau 27 μ → μ.rowLens = edge → Both (finiteSource 17) μ

def Covered : Prop := ∀ x y : ℕ, 2 ≤ x → x ≤ 12 → y ≤ x → 0 < y → x ≤ max 2 y+3 →
    ∃ hs, checked x y hs = true

attribute [local irreducible] finiteSource signedMultiplicity in
theorem realize_27 {μ : YoungDiagram} (t : Tableau 27 μ) (H : Covered) (base : Compact) (exc : Edge)
    (height : 7 ≤ μ.colLen 0) (wide : 2 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ max 2 (μ.rowLen 1)+3) :
    Both (finiteSource 17) μ := by
  have area : μ.card = 27 := by simpa using (Fintype.card_congr t).symm
  have small : μ.rowLen 0 ≤ 12 := by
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

  · apply Scheme.signed valid27 area height wide
    rw [rows]
    right
    right
    have eq : (table27.useAt (μ.rowLen 0)).extra.sum = 3 := by
      unfold Scheme.useAt
      split <;>rfl
    rw [eq]
    exact rank3_sound hit
  split at hit
  · have P := of_decide_eq_true hit
    rw [←rows] at P
    exact route_sound t P
  split at hit
  · have P := of_decide_eq_true hit
    rw [←rows] at P
    exact listed_sound base P
  exact exc t (rows.trans (of_decide_eq_true hit))

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_27 (H : Covered) (base : Compact) (exc : Edge) {μ : YoungDiagram} (t : Tableau 27 μ) (req : ExteriorRequired μ)
    (height : 3 ≤ μ.colLen 0) (bound : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 11) :
    Both (finiteSource 17) μ := by
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 11 (by decide) t three bound
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary 11 (by decide) (by decide) t four bound
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary 11 (by decide) (by decide) t five bound
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows 11 (by decide) (by decide) t six bound
  have h : 7 ≤ μ.colLen 0 := by omega

  rw [show stripGap 11 = 4 by decide +kernel] at bound
  have pos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr height)
  have m := μ.rowLen_anti 0 2 (by decide)
  exact realize_27 t H base exc h (by unfold ExteriorRequired at req;omega) (by omega)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem optimal_of_edge (H : Covered) (base : Compact) (exc : Edge) (a : Tableau 27 (finiteSource 17)) :
    OptimalSplitSource a := by
  refine strip_step 11 (base24 _ (by decide +kernel) (by decide +kernel) _) ?_ a
  intro b μ t req height bound
  have R := narrow_27 H base exc t req height bound
  exact ⟨(R true).2 _ _ t,(R false).2 _ _ t⟩

#print axioms optimal_of_edge
end
end KiwiLean.S0047.FiniteCore.TwentySeven
