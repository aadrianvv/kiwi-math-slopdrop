module
public import KiwiLean.Wave39_8Witness
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Tactic.FinCases

/-! Identify the graph predicate used by the cut proof with ordinary, non-induced C₄-freeness. -/
public section
namespace KiwiLean.Wave39_8
open SimpleGraph

theorem free_cycleGraph_four_iff {V : Type*} (G : SimpleGraph V) :
    (cycleGraph 4).Free G ↔ NoFourCycle G := by
  constructor
  · intro hf v u x w hvx huw hvu hux hxw hwv
    let f (i : Fin 4) : V := match i.val with | 0 => v | 1 => u | 2 => x | _ => w
    apply hf
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact hvu | exact hvu.symm | exact hux | exact hux.symm
        | exact hxw | exact hxw.symm | exact hwv | exact hwv.symm
        | exact False.elim ((by decide : ¬ _) hij)
    · intro i j hij
      change f i = f j at hij
      fin_cases i <;> fin_cases j <;> first
        | rfl | exact (hvx hij).elim | exact (hvx hij.symm).elim
        | exact (huw hij).elim | exact (huw hij.symm).elim
        | exact (hvu.ne hij).elim | exact (hvu.ne hij.symm).elim
        | exact (hux.ne hij).elim | exact (hux.ne hij.symm).elim
        | exact (hxw.ne hij).elim | exact (hxw.ne hij.symm).elim
        | exact (hwv.ne hij).elim | exact (hwv.ne hij.symm).elim
  · rintro hn ⟨f⟩
    exact hn (v := f 0) (u := f 1) (x := f 2) (w := f 3)
      (fun h => (by decide : (0 : Fin 4) ≠ 2) (f.injective h))
      (fun h => (by decide : (1 : Fin 4) ≠ 3) (f.injective h))
      (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1))
      (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2))
      (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3))
      (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 3 0))

theorem cycle_four_lower : 301 ≤ extremalNumber 70 (cycleGraph 4) := by
  have h := card_edgeFinset_le_extremalNumber ((free_cycleGraph_four_iff _).mpr witnessGraph_noFourCycle)
  simpa only [witnessGraph_card_edges, Fintype.card_fin] using h

end KiwiLean.Wave39_8
