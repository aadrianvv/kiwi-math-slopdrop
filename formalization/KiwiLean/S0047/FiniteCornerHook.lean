import KiwiLean.S0047.FiniteCornerThree
import KiwiLean.S0047.FiniteCornerFloor
import KiwiLean.S0047.ExteriorUniversality

/-! No target in the residual finite atlas can have all but one box
in its first column. This applies to every prescribed degree from 15. -/
namespace KiwiLean.S0047.FiniteCore
open OAI.Saxl CriticalHook YoungDiagram Shape
noncomputable section

theorem finite_corner_hook {i : Fin 55} (h : 5 ≤ i.val) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ) (req : ExteriorRequired μ)
    (tall : i.val+9 ≤ μ.colLen 0) : Both (finiteSource i) μ := by
  let n := i.val+9
  have hn : 1 < n+1 := by unfold n;omega
  let q := conjugateHook (n+1) 1 hn
  have size : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
  have wide : 2 ≤ μ.rowLen 0 := by
    have := mem_iff_lt_rowLen.mp (show (0,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
    unfold ExteriorRequired at req
    omega
  have E : partitionDiagram q = μ := by
    apply YoungGraph.diagram_ext_cells
    apply Finset.eq_of_subset_of_card_le
    · rintro ⟨a,b⟩ hb
      change (a,b) ∈ YoungDiagram.ofPartition (conjugateHook (n+1) 1 hn) at hb
      change (a,b) ∈ μ
      rw [mem_iff_lt_rowLen,hook_row] at hb
      split_ifs at hb with ha lt
      · subst a
        exact mem_iff_lt_rowLen.mpr (by omega)
      · have : b = 0 := by omega
        subst b
        apply mem_iff_lt_colLen.mpr
        unfold n at lt
        omega
      omega
    change μ.card ≤ (YoungDiagram.ofPartition q).card
    rw [size,card_ofPartition]
  rw [←E]
  obtain ⟨S,count,good⟩ := finite_predecessors h
  let a := canonicalTableau _ (finiteSource_card i)
  intro p
  apply Occurs.from_one a (partitionTableau q)
  exact hook_of_three_predecessors (n:=n) a (finiteSource_self_conjugate i) hn S count good p

#print axioms finite_corner_hook
end
end KiwiLean.S0047.FiniteCore
