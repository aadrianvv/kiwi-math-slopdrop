import KiwiLean.S0047.FiniteNearRow
import KiwiLean.S0047.FiniteSources
import KiwiLean.S0047.RimRows

namespace KiwiLean.S0047.FiniteCore.Slim27
noncomputable section
open YoungDiagram OAI.Saxl OAI.Saxl.Columns Shape

def ConjugateTable (u v:List ℕ):Prop :=
  v.SortedGE ∧ (∀x∈v,0<x) ∧ ∀i:Fin (u.sum+v.length),
    u.countP (fun n=>decide (i.val<n))=readRow v i.val
instance (u v:List ℕ):Decidable (ConjugateTable u v):=by unfold ConjugateTable;infer_instance

theorem source_turn {u v:List ℕ} (H:ConjugateTable u v):
    (rowsShape u).transpose=rowsShape v:=by
  obtain ⟨sort,pos,tab⟩:=H
  let D:=ofRowLens v sort
  have E:D.rowLens=v:=rowLens_ofRowLens_eq_self pos
  rw [←E,rowsShape_rowLens]
  change (columnShape u).transpose.transpose=D
  rw [transpose_transpose]
  apply eq_of_rows;intro i
  rw [columnShape_rowLen,←readRow_rowLens,E]
  by_cases h:i<u.sum+v.length
  · exact tab ⟨i,h⟩
  have hi:v.length≤ i:=by omega
  rw [readRow,List.getElem?_eq_none hi]
  change u.countP (fun n=>decide (i<n))=0
  apply List.countP_eq_zero.mpr;intro x hx
  have hx':x≤u.sum:=List.le_sum_of_mem hx
  simp [show ¬i<x by omega]


def ShortTurn (u v : List ℕ) : Prop :=
  v.SortedGE ∧ (∀ x ∈ v, 0 < x) ∧ (∀ x ∈ u, x ≤ v.length) ∧
  ∀ i ∈ List.range v.length, u.countP (fun n => decide (i < n)) = readRow v i

instance (u v : List ℕ) : Decidable (ShortTurn u v) := by
  unfold ShortTurn
  infer_instance

theorem short_turn {u v : List ℕ} (H : ShortTurn u v) : ConjugateTable u v := by
  obtain ⟨sort,pos,max,tab⟩ := H
  refine ⟨sort,pos,?_⟩
  intro i
  by_cases h : i.val < v.length
  · exact tab _ (List.mem_range.mpr h)
  rw [readRow,List.getElem?_eq_none (le_of_not_gt h)]
  change u.countP (fun n => decide (i.val < n)) = 0
  apply List.countP_eq_zero.mpr
  intro x hx
  exact fun H => (not_lt.mpr ((max x hx).trans (le_of_not_gt h))) (of_decide_eq_true H)


theorem source_as_rows (i:Fin 55):rowsShape (finiteSourceRows i)=finiteSource i:=by
  have pos:∀j:Fin 55,∀k∈finiteSourceRows j,0<k:=by decide
  have E:(finiteSource i).rowLens=finiteSourceRows i:=rowLens_ofRowLens_eq_self (pos i)
  rw [←E,rowsShape_rowLens]



#print axioms source_turn
#print axioms short_turn
#print axioms source_as_rows
end
end KiwiLean.S0047.FiniteCore.Slim27
