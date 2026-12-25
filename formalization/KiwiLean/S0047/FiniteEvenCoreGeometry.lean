import KiwiLean.S0047.FiniteSixCorePackets
import KiwiLean.S0047.RimRows
/-! A row multiset is transposed only on the source, tested by all of its literal row counts. -/
namespace KiwiLean.S0047.FiniteCore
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

theorem two_packets {u c d mid fs:List ℕ} {a s x y:ℕ}
    (seed:Both (rowsShape u) (twoRow a s)) (sfit:2*s≤a)
    (turn:ConjugateTable (u++c) mid) (P:(mid++d).Perm fs)
    (cpos:∀k∈c,0<k) (cmass:0<c.sum) (cmax:∀k∈c,2*(k*c.count k)≤c.sum+1)
    (dpos:∀k∈d,0<k) (dmass:0<d.sum) (dmax:∀k∈d,2*(k*d.count k)≤d.sum+1)
    (cx:2*x≤c.sum) (dy:2*y≤d.sum):
    Both (rowsShape fs) (twoRow (a+c.sum+d.sum) (s+x+y)):=by
  have A:=seed.vertical (residual_two_rows c cpos cmass cmax x cx)
  rw [←rowsShape_append,twoRow_hAdd sfit cx] at A
  have B:Both (rowsShape mid) (twoRow (a+c.sum) (s+x)):=by
    intro p;rw [←source_turn turn];exact (A p).source_transpose
  have G:=B.vertical (residual_two_rows d dpos dmass dmax y dy)
  rw [←rowsShape_append,rowsShape_perm P,twoRow_hAdd (by omega:2*(s+x)≤a+c.sum) dy] at G
  exact G

#print axioms two_packets
end
end KiwiLean.S0047.FiniteCore
