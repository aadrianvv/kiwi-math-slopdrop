import KiwiLean.S0047.FinitePairWidth
import KiwiLean.S0047.FiniteCornerHook
import KiwiLean.S0047.FiniteAtlas22
import KiwiLean.S0047.FiniteDonorInduction

/-! The two highest possible residual heights are excluded in every
remaining degree. This includes both two-column and hook targets. -/
namespace KiwiLean.S0047.FiniteCore
open OAI.Saxl CriticalHook YoungDiagram Shape
noncomputable section

theorem finite_pair_tall {i : Fin 55} (h : 12 ≤ i.val) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ) (req : ExteriorRequired μ)
    (tall : i.val+8 ≤ μ.colLen 0) : Both (finiteSource i) μ := by
  by_cases top : i.val+9 ≤ μ.colLen 0
  · exact finite_corner_hook (by omega : 5 ≤ i.val) t req top
  by_cases wide : 3 ≤ μ.rowLen 0
  · exact finite_pair_hook h t wide tall
  have size : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
  let r := μ.toPartition size
  have E : partitionDiagram r = μ := ofPartition_toPartition size
  have W : (partitionDiagram r).rowLen 0 ≤ 2 := by rw [E];omega
  have H : (partitionDiagram r).colLen 0 = i.val+8 := by rw [E];omega
  rw [←E]
  obtain ⟨S,count,good⟩ := finite_pair_family h
  let a := canonicalTableau _ (finiteSource_card i)
  intro p
  apply Occurs.from_one a (partitionTableau r)
  exact pair_width_positive (n:=i.val+8) a (finiteSource_self_conjugate i) (by omega)
    p S count good W H

theorem base22 (i : Fin 55) (lo : 5 ≤ i.val) (up : i.val ≤ 12) : Solved i := by
  by_cases first : i.val ≤ 11
  · exact base21 i lo first
  have E : i = 12 := by omega
  subst i
  exact FiniteAtlas22.degree_22_optimal

theorem from_shifted_twenty_two (rest : ShiftResidual 12) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_shift_residual (by decide) base22 rest n hn

#print axioms finite_pair_tall
#print axioms from_shifted_twenty_two
end
end KiwiLean.S0047.FiniteCore
