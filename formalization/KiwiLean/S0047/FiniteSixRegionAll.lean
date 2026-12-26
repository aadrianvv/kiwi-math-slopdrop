import KiwiLean.S0047.FiniteOff24
import KiwiLean.S0047.FiniteSixValid26
import KiwiLean.S0047.FiniteSixValid30
import KiwiLean.S0047.FiniteSixValid37
import KiwiLean.S0047.FiniteSixValid40
import KiwiLean.S0047.FiniteSixValid46
import KiwiLean.S0047.FiniteSixValid50
import KiwiLean.S0047.FiniteSixValid56
import KiwiLean.S0047.FiniteSixValid60
import KiwiLean.S0047.FiniteSixValid62

/-! After the six-row inequalities only 3,051 listed targets remain in active degrees 26–64. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def sixExceptions (s : Fin 49) : List SixLabel :=
  match s.val with
  | 10 => sixEx26
  | 11 => sixEx27
  | 12 => sixEx28
  | 13 => sixEx29
  | 14 => sixEx30
  | 15 => sixEx31
  | 16 => sixEx32
  | 17 => sixEx33
  | 18 => sixEx34
  | 19 => sixEx35
  | 21 => sixEx37
  | 22 => sixEx38
  | 23 => sixEx39
  | 24 => sixEx40
  | 25 => sixEx41
  | 26 => sixEx42
  | 27 => sixEx43
  | 28 => sixEx44
  | 30 => sixEx46
  | 31 => sixEx47
  | 32 => sixEx48
  | 33 => sixEx49
  | 34 => sixEx50
  | 35 => sixEx51
  | 36 => sixEx52
  | 37 => sixEx53
  | 38 => sixEx54
  | 40 => sixEx56
  | 41 => sixEx57
  | 42 => sixEx58
  | 43 => sixEx59
  | 44 => sixEx60
  | 45 => sixEx61
  | 46 => sixEx62
  | 47 => sixEx63
  | 48 => sixEx64
  | _ => []
theorem six_exception_count : (List.ofFn (fun s : Fin 49 => (sixExceptions s).length)).sum = 3051 := by
  decide +kernel

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
private theorem from_cones {i : Fin 55} {g : ℕ} (P : List SixCone) (E : List SixLabel)
    (all : sixAll (i.val+10) g (sixCovered P E) = true)
    (good : ∀ p ∈ P, SixCone.valid i p)
    {μ : YoungDiagram} (t : Tableau (i.val+10) μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+g) (miss : sixLabel μ ∉ E) :
    Both (finiteSource i) μ := by
  have size : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
  have H := six_all_at all size height thin
  simp only [sixCovered,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at H
  obtain ⟨p,hp,hit⟩ := H.resolve_right miss
  exact good p hp t height hit

theorem six_by_inequalities (s : Fin 49) (active : Active (stripIndex s))
    (large : 26 ≤ (stripIndex s).val+10)
    {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ)
    (height : μ.colLen 0 = 6) (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s)
    (miss : sixLabel μ ∉ sixExceptions s) : Both (finiteSource (stripIndex s)) μ := by
  unfold Active at active
  unfold stripIndex at active large
  simp only at active large
  have cases : s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 30 ∨ s = 31 ∨ s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 40 ∨ s = 41 ∨ s = 42 ∨ s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show stripGap 10 = 4 by decide +kernel] at thin
    exact from_cones (i:=16) sixCones26 sixEx26 sixRegion26 sixCones26_valid t height thin miss
  · rw [show stripGap 11 = 4 by decide +kernel] at thin
    exact from_cones (i:=17) sixCones27 sixEx27 sixRegion27 sixCones27_valid t height thin miss
  · rw [show stripGap 12 = 6 by decide +kernel] at thin
    exact from_cones (i:=18) sixCones28 sixEx28 sixRegion28 sixCones28_valid t height thin miss
  · rw [show stripGap 13 = 6 by decide +kernel] at thin
    exact from_cones (i:=19) sixCones29 sixEx29 sixRegion29 sixCones29_valid t height thin miss
  · rw [show stripGap 14 = 2 by decide +kernel] at thin
    exact from_cones (i:=20) sixCones30 sixEx30 sixRegion30 sixCones30_valid t height thin miss
  · rw [show stripGap 15 = 2 by decide +kernel] at thin
    exact from_cones (i:=21) sixCones31 sixEx31 sixRegion31 sixCones31_valid t height thin miss
  · rw [show stripGap 16 = 2 by decide +kernel] at thin
    exact from_cones (i:=22) sixCones32 sixEx32 sixRegion32 sixCones32_valid t height thin miss
  · rw [show stripGap 17 = 4 by decide +kernel] at thin
    exact from_cones (i:=23) sixCones33 sixEx33 sixRegion33 sixCones33_valid t height thin miss
  · rw [show stripGap 18 = 4 by decide +kernel] at thin
    exact from_cones (i:=24) sixCones34 sixEx34 sixRegion34 sixCones34_valid t height thin miss
  · rw [show stripGap 19 = 2 by decide +kernel] at thin
    exact from_cones (i:=25) sixCones35 sixEx35 sixRegion35 sixCones35_valid t height thin miss
  · rw [show stripGap 21 = 6 by decide +kernel] at thin
    exact from_cones (i:=27) sixCones37 sixEx37 sixRegion37 sixCones37_valid t height thin miss
  · rw [show stripGap 22 = 8 by decide +kernel] at thin
    exact from_cones (i:=28) sixCones38 sixEx38 sixRegion38 sixCones38_valid t height thin miss
  · rw [show stripGap 23 = 9 by decide +kernel] at thin
    exact from_cones (i:=29) sixCones39 sixEx39 sixRegion39 sixCones39_valid t height thin miss
  · rw [show stripGap 24 = 2 by decide +kernel] at thin
    exact from_cones (i:=30) sixCones40 sixEx40 sixRegion40 sixCones40_valid t height thin miss
  · rw [show stripGap 25 = 2 by decide +kernel] at thin
    exact from_cones (i:=31) sixCones41 sixEx41 sixRegion41 sixCones41_valid t height thin miss
  · rw [show stripGap 26 = 4 by decide +kernel] at thin
    exact from_cones (i:=32) sixCones42 sixEx42 sixRegion42 sixCones42_valid t height thin miss
  · rw [show stripGap 27 = 4 by decide +kernel] at thin
    exact from_cones (i:=33) sixCones43 sixEx43 sixRegion43 sixCones43_valid t height thin miss
  · rw [show stripGap 28 = 2 by decide +kernel] at thin
    exact from_cones (i:=34) sixCones44 sixEx44 sixRegion44 sixCones44_valid t height thin miss
  · rw [show stripGap 30 = 6 by decide +kernel] at thin
    exact from_cones (i:=36) sixCones46 sixEx46 sixRegion46 sixCones46_valid t height thin miss
  · rw [show stripGap 31 = 8 by decide +kernel] at thin
    exact from_cones (i:=37) sixCones47 sixEx47 sixRegion47 sixCones47_valid t height thin miss
  · rw [show stripGap 32 = 6 by decide +kernel] at thin
    exact from_cones (i:=38) sixCones48 sixEx48 sixRegion48 sixCones48_valid t height thin miss
  · rw [show stripGap 33 = 2 by decide +kernel] at thin
    exact from_cones (i:=39) sixCones49 sixEx49 sixRegion49 sixCones49_valid t height thin miss
  · rw [show stripGap 34 = 8 by decide +kernel] at thin
    exact from_cones (i:=40) sixCones50 sixEx50 sixRegion50 sixCones50_valid t height thin miss
  · rw [show stripGap 35 = 4 by decide +kernel] at thin
    exact from_cones (i:=41) sixCones51 sixEx51 sixRegion51 sixCones51_valid t height thin miss
  · rw [show stripGap 36 = 2 by decide +kernel] at thin
    exact from_cones (i:=42) sixCones52 sixEx52 sixRegion52 sixCones52_valid t height thin miss
  · rw [show stripGap 37 = 2 by decide +kernel] at thin
    exact from_cones (i:=43) sixCones53 sixEx53 sixRegion53 sixCones53_valid t height thin miss
  · rw [show stripGap 38 = 8 by decide +kernel] at thin
    exact from_cones (i:=44) sixCones54 sixEx54 sixRegion54 sixCones54_valid t height thin miss
  · rw [show stripGap 40 = 6 by decide +kernel] at thin
    exact from_cones (i:=46) sixCones56 sixEx56 sixRegion56 sixCones56_valid t height thin miss
  · rw [show stripGap 41 = 6 by decide +kernel] at thin
    exact from_cones (i:=47) sixCones57 sixEx57 sixRegion57 sixCones57_valid t height thin miss
  · rw [show stripGap 42 = 2 by decide +kernel] at thin
    exact from_cones (i:=48) sixCones58 sixEx58 sixRegion58 sixCones58_valid t height thin miss
  · rw [show stripGap 43 = 8 by decide +kernel] at thin
    exact from_cones (i:=49) sixCones59 sixEx59 sixRegion59 sixCones59_valid t height thin miss
  · rw [show stripGap 44 = 11 by decide +kernel] at thin
    exact from_cones (i:=50) sixCones60 sixEx60 sixRegion60 sixCones60_valid t height thin miss
  · rw [show stripGap 45 = 10 by decide +kernel] at thin
    exact from_cones (i:=51) sixCones61 sixEx61 sixRegion61 sixCones61_valid t height thin miss
  · rw [show stripGap 46 = 11 by decide +kernel] at thin
    exact from_cones (i:=52) sixCones62 sixEx62 sixRegion62 sixCones62_valid t height thin miss
  · rw [show stripGap 47 = 2 by decide +kernel] at thin
    exact from_cones (i:=53) sixCones63 sixEx63 sixRegion63 sixCones63_valid t height thin miss
  · rw [show stripGap 48 = 2 by decide +kernel] at thin
    exact from_cones (i:=54) sixCones64 sixEx64 sixRegion64 sixCones64_valid t height thin miss

def DisplayResidual (k : ℕ) : Prop :=
  ∀ s : Fin 49, k < (stripIndex s).val → Active (stripIndex s) →
    ∀ (a : Tableau ((stripIndex s).val+10) (finiteSource (stripIndex s)))
      {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ),
    ExteriorRequired μ → 6 ≤ μ.colLen 0 → μ.colLen 0 ≤ (stripIndex s).val+6 →
    (26 ≤ (stripIndex s).val+10 → μ.colLen 0 = 6 → sixLabel μ ∈ sixExceptions s) →
    μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s →
    (∀ p : Fin 23, triIndex p = stripIndex s → μ.rowLen 0 < max 2 (μ.rowLen 1)+triGap p) →
    ¬ HasShift (stripIndex s) μ → AvoidsRectangles (stripIndex s) μ →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem four_off_of_display {k : ℕ} (rest : DisplayResidual k) : FourOffResidual k := by
  intro s hi active a μ t req height tall thin small noShift noRect
  by_cases near : 26 ≤ (stripIndex s).val+10 ∧ μ.colLen 0 = 6 ∧ sixLabel μ ∉ sixExceptions s
  · have H := six_by_inequalities s active near.1 t near.2.1 thin near.2.2
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  apply rest s hi active a t req height tall _ thin small noShift noRect
  intro large sixRows
  exact by_contra (fun e => near ⟨large,sixRows,e⟩)

theorem from_display_twenty_four (rest : DisplayResidual 14) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_four_off_24 (four_off_of_display rest) n hn

#print axioms six_exception_count
#print axioms from_display_twenty_four
end
end KiwiLean.S0047.FiniteCore
