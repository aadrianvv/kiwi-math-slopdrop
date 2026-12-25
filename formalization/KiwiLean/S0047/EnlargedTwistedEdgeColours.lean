import KiwiLean.S0047.EnlargedTwistedEdgeHall
import KiwiLean.S0047.EnlargedTwistedSlimColours
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Finset
open scoped BigOperators

private lemma counted (V:ℕ→Fin w→ℕ) (o:ℕ) (ds:List ℕ)
    (H:∀i:Fin ds.length,(∑j,V (o+i.val) j)=ds.get i):Counts V o ds:=by
  induction ds generalizing o with
  | nil=>trivial
  | cons x xs ih=>
    constructor
    · simpa only [Fin.val_zero,Nat.add_zero,List.get_eq_getElem,List.getElem_cons_zero] using H (0:Fin (x::xs).length)
    · apply ih
      intro i;have X:=H i.succ
      simpa only [Fin.val_succ,List.get_eq_getElem,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using X

theorem edge_slot_colours {w:ℕ} (z:Fin (w+1)→ℕ) (ds:List ℕ) (balance:ds.sum=∑j,z j)
    (first:z 0≤ds.length) (rest:∀j:Fin w,z j.succ≤2) (pos:∀x∈ds,0<x)
    (ones:∀x∈ds,2*x+z 0≤ds.sum):
    ∃V:ℕ→Fin (w+1)→ℕ,(∀c j,V c j≤1) ∧ Counts V 0 ds ∧ (∀j,blockLoad V 0 ds.length j=z j):=by
  obtain ⟨H,row,col⟩:=edge_slot_fill ds.get z ((Demand.sum_get ds).trans balance)
    (fun i=>pos _ (ds.get_mem i)) (by simpa only [Fintype.card_fin] using first) rest
    (fun i=>(ones _ (ds.get_mem i)).trans_eq balance)
  let V:=fun c (j:Fin (w+1))=>bitsOf H c j.succ
  refine ⟨V,fun c j=>bits_bound H c j.succ,counted V 0 ds ?_,fun j=>(bits_total_succ H j).trans (col j)⟩
  intro i
  have B:=bits_mass H i
  rw [Fin.sum_univ_succ,bits_zero,Nat.zero_add] at B
  simpa only [V,Nat.zero_add] using B.trans (row i)

#print axioms edge_slot_colours
end
end KiwiLean.S0047.ColumnLR
