import KiwiLean.S0047.EnlargedTwistedEdgeColours
import KiwiLean.S0047.EnlargedTwistedEdgePalette
import KiwiLean.S0047.EnlargedTwistedSlimAllocation
/-! Genuine four-column flip allocation on the even high-width edge. Reserve
the full ten-cell sign column of the staircase of size four and reserve all
short-arm boxes in separate positive columns. All non-head residual loads
are at most two, and the head needs at most one box from each colour. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Finset
open scoped BigOperators

theorem edge_true_allocation {m r x y:ℕ} (μ:YoungDiagram) (xs:List ℕ)
    (hm:22≤m) (even:m%2=0) (R:2*r≤3*m+4) (area:μ.card=(staircase m).card+2*r)
    (wide:10≤x) (bound:x≤2*m) (rows:μ.rowLens=x::y::xs) (other:∀v∈y::xs,v≤2):
    let B:=slimBottom (w:=xs.length) 10 0 r
    let ds:=edgePalette m r
    r≤xs.length ∧ ∃V:ℕ→Fin (xs.length+2)→ℕ,(∀c j,V c j≤1) ∧ Counts V 0 ds ∧
        ∀j,blockLoad V 0 ds.length j+B j=slimCap x y xs j:=by
  let cap:=slimCap x y xs
  let B:=slimBottom (w:=xs.length) 10 0 r
  let z:=fun j=>cap j-B j
  let ds:=edgePalette m r
  have large:11*m≤(staircase m).card:=by
    rw [staircase_card];have h:=Nat.mul_le_mul_right m (by omega:22≤m+1);rw [Nat.mul_comm (m+1) m] at h;omega
  have sumrows:(x::y::xs).sum=μ.card:=rows ▸ μ.sum_rowLens_eq_card
  have yb:y≤2:=other _ (by simp)
  have tailB:∀v∈xs,v≤2:=fun v h=>other v (List.mem_cons_of_mem _ h)
  have fit:r≤xs.length:=by
    have H:=sum_le_slot_bound 2 xs tailB
    simp only [List.sum_cons] at sumrows
    omega
  have pos(j:Fin xs.length):0<xs.get j:=μ.pos_of_mem_rowLens _
    (by rw [rows];exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (xs.get_mem j)))
  have capOK(j):B j≤cap j:=slim_bottom_fit r 10 0 x y xs.get wide (Nat.zero_le _) pos j
  have massC:(∑j,cap j)=μ.card:=by
    rw [←List.sum_ofFn,show List.ofFn cap=μ.rowLens by simp [cap,slimCap,List.ofFn_succ,rows],μ.sum_rowLens_eq_card]
  have massB:(∑j,B j)=10+r:=by
    simp only [B,slimBottom,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,slim_short_mass fit,Nat.zero_add]
  have added:(∑j,z j)+(∑j,B j)=∑j,cap j:=by
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro j _;exact Nat.sub_add_cancel (capOK j)
  rw [massC,area,massB] at added
  have M:(∑j,z j)=(staircase m).card+r-10:=by omega
  obtain ⟨len,total,weights⟩:=edge_palette (r:=r) hm even R
  have card:triangle m=(staircase m).card:=by rw [staircase_card];rfl
  rw [card] at total
  have F:(edgePalette m r).sum=(staircase m).card+r-10:=by omega
  have first:z 0=x-10:=rfl
  have tail(j:Fin (xs.length+1)):z j.succ≤2:=by
    refine (Nat.sub_le _ _).trans ?_
    change (Fin.cases y xs.get j)≤2
    exact Fin.cases yb (fun i=>tailB _ (xs.get_mem i)) j
  obtain ⟨V,bits,C,all⟩:=edge_slot_colours z ds (F.trans M.symm)
    (by change z 0≤(edgePalette m r).length;omega) tail
    (fun v hv=>(weights v hv).1) (fun v hv=>by have A:=(weights v hv).2;change 2*v+z 0≤(edgePalette m r).sum;omega)
  exact ⟨fit,V,bits,C,fun j=> (congrArg (·+B j) (all j)).trans (Nat.sub_add_cancel (capOK j))⟩
#print axioms edge_true_allocation
end
end KiwiLean.S0047.ColumnLR
