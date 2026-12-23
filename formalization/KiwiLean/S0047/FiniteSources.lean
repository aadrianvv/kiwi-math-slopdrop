import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Tactic

/-! The 55 simultaneous candidate diagrams are finite witness data. Both their sizes and their
self-conjugacy are kernel-checked independently of any character calculation. -/
namespace KiwiLean.S0047

private def sourceTable : List (List ℕ) :=
  [
    [4,3,2,1],
    [4,3,3,1],
    [5,3,2,1,1],
    [5,3,3,1,1],
    [5,4,2,2,1],
    [5,4,3,2,1],
    [6,4,2,2,1,1],
    [6,4,3,2,1,1],
    [7,4,2,2,1,1,1],
    [6,5,3,2,2,1],
    [7,5,2,2,2,1,1],
    [7,5,3,2,2,1,1],
    [6,5,4,4,2,1],
    [7,5,4,3,2,1,1],
    [7,5,4,4,2,1,1],
    [8,5,4,3,2,1,1,1],
    [7,6,4,4,2,2,1],
    [8,6,4,3,2,2,1,1],
    [7,6,5,4,3,2,1],
    [8,6,5,3,3,2,1,1],
    [8,6,5,4,3,2,1,1],
    [9,6,5,3,3,2,1,1,1],
    [9,6,5,4,3,2,1,1,1],
    [9,7,5,3,3,2,2,1,1],
    [9,7,5,4,3,2,2,1,1],
    [10,7,5,3,3,2,2,1,1,1],
    [9,7,6,4,3,3,2,1,1],
    [10,7,6,3,3,3,2,1,1,1],
    [9,7,6,5,4,3,2,1,1],
    [9,7,6,5,5,3,2,1,1],
    [10,7,6,5,4,3,2,1,1,1],
    [10,7,6,5,5,3,2,1,1,1],
    [10,8,6,5,4,3,2,2,1,1],
    [10,8,6,5,5,3,2,2,1,1],
    [11,8,6,5,4,3,2,2,1,1,1],
    [10,8,7,5,5,3,3,2,1,1],
    [11,8,7,5,4,3,3,2,1,1,1],
    [10,8,7,6,5,4,3,2,1,1],
    [11,9,7,5,4,3,3,2,2,1,1],
    [11,8,7,6,5,4,3,2,1,1,1],
    [11,9,7,6,4,4,3,2,2,1,1],
    [11,9,7,6,5,4,3,2,2,1,1],
    [12,9,7,6,4,4,3,2,2,1,1,1],
    [12,9,7,6,5,4,3,2,2,1,1,1],
    [12,9,8,6,4,4,3,3,2,1,1,1],
    [12,9,8,6,5,4,3,3,2,1,1,1],
    [12,10,8,6,4,4,3,3,2,2,1,1],
    [12,10,8,6,5,4,3,3,2,2,1,1],
    [13,10,8,6,4,4,3,3,2,2,1,1,1],
    [12,10,8,7,5,4,4,3,2,2,1,1],
    [12,9,8,7,6,6,4,3,2,1,1,1],
    [12,10,8,7,6,5,4,3,2,2,1,1],
    [12,10,8,7,6,6,4,3,2,2,1,1],
    [13,10,8,7,6,5,4,3,2,2,1,1,1],
    [13,10,8,7,6,6,4,3,2,2,1,1,1]]

def finiteSourceRows (i : Fin 55) : List ℕ := sourceTable[i.val]!

private def sourceOK (m : ℕ) (rows : List ℕ) : Prop :=
  rows.SortedGE ∧ (∀ x ∈ rows, 0 < x ∧ x ≤ rows.length) ∧ rows.sum = m ∧
  ∀ i j : Fin rows.length, (j.val < rows[i.val]) ↔ (i.val < rows[j.val])

private instance (m : ℕ) (rows : List ℕ) : Decidable (sourceOK m rows) := by
  unfold sourceOK
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tableOK : ∀ i : Fin 55, sourceOK (i.val+10) (finiteSourceRows i) := by decide

/-- Literal finite self-conjugate witness of degree 10+i. -/
def finiteSource (i : Fin 55) : YoungDiagram :=
  YoungDiagram.ofRowLens (finiteSourceRows i) (tableOK i).1

theorem finiteSource_card (i : Fin 55) : (finiteSource i).card = i.val+10 := by
  rw [← YoungDiagram.sum_rowLens_eq_card, finiteSource,
    YoungDiagram.rowLens_ofRowLens_eq_self (fun x hx => ((tableOK i).2.1 x hx).1)]
  exact (tableOK i).2.2.1

theorem finiteSource_self_conjugate (i : Fin 55) : (finiteSource i).transpose = finiteSource i := by
  ext ⟨a,b⟩
  change (a,b) ∈ (finiteSource i).transpose ↔ (a,b) ∈ finiteSource i
  rw [YoungDiagram.mem_transpose]
  simp only [finiteSource, YoungDiagram.mem_ofRowLens, Prod.swap_prod_mk]
  constructor
  · rintro ⟨hb,hba⟩
    have ha : a < (finiteSourceRows i).length :=
      hba.trans_le (((tableOK i).2.1 _ (List.getElem_mem hb)).2)
    exact ⟨ha, ((tableOK i).2.2.2 ⟨a,ha⟩ ⟨b,hb⟩).mpr hba⟩
  · rintro ⟨ha,hab⟩
    have hb : b < (finiteSourceRows i).length :=
      hab.trans_le (((tableOK i).2.1 _ (List.getElem_mem ha)).2)
    exact ⟨hb, ((tableOK i).2.2.2 ⟨a,ha⟩ ⟨b,hb⟩).mp hab⟩

#print axioms finiteSource_card
#print axioms finiteSource_self_conjugate
end KiwiLean.S0047
