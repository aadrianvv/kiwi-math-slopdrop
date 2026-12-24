import KiwiLean.S0047.NarrowFourRowMass
/-! Exact loss under hook removal and capping, including the complete
tail case rather than an a priori bound on the number of large columns. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

def overflow (μ:YoungDiagram) (j t:ℕ):Finset (Fin (μ.colLen 0)):=
  univ.filter (fun i=>j.choose 2<i.val ∧ t<μ.rowLen i.val)

theorem truncated_hook_loss (μ:YoungDiagram) {j:ℕ} (p:0<j)
    (height:j.choose 2+1≤μ.colLen 0) (t:ℕ):
    (∑i:Fin (μ.colLen 0),min (μ.rowLen i.val) (t+1))≤
      (∑i,min (residualHeight μ j i) t)+(j+j.choose 2)+(overflow μ j t).card:=by
  rw [←hook_cost μ p height]
  have P(i:Fin (μ.colLen 0)):min (μ.rowLen i.val) (t+1)≤min (residualHeight μ j i) t+
    hookRemoved μ j i+(if i∈overflow μ j t then 1 else 0):=by
    simp only [residualHeight,hookRemoved,overflow,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have H:=sum_le_sum (s:=univ) (fun i _=>P i)
  simpa only [sum_add_distrib,←card_filter,filter_mem_eq_inter,univ_inter] using H

theorem rank_with_tail_count (μ:YoungDiagram) {j m t:ℕ} (jp:2≤j) (fits:j≤m)
    (degree:μ.card=demandPrefix m m) (first:μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3≤2*m-1)
    (height:j.choose 2+1≤μ.colLen 0) (start:j≤t+1) (stop:t≤m)
    (four:t+1≤μ.rowLen 3):
    demandPrefix m (t+1)+j≤ (∑i,min (residualHeight μ j i) t)+(overflow μ j t).card:=by
  have E:=truncated_hook_loss μ (by omega:0<j) height t
  have H:=four_row_density μ (by omega:2≤m) degree first (by omega:0<t+1) four
  have F:=prefix_closed (m:=m) (k:=t+1) (by omega)
  have J:=Nat.choose_le_choose 2 start
  rw [Nat.add_mul,Nat.mul_comm m (t+1)] at H
  omega
#print axioms truncated_hook_loss
#print axioms rank_with_tail_count
end
end KiwiLean.S0047.NarrowGate
