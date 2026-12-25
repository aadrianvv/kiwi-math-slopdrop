import KiwiLean.S0047.EnlargedTwistedEdgeColours
import KiwiLean.S0047.EnlargedTwistedHookBudget
import KiwiLean.S0047.EnlargedTwistedHookPalette
import KiwiLean.S0047.EnlargedTwistedSlimAllocation
/-! For the large-hook edge under the two-arm width, the adaptive bottom
cut reserves a tall column and puts any excess in the long supply of
singleton slots. No determinant or real-relaxation argument is needed. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Finset
open scoped BigOperators

theorem hook_actual_allocation {m r x y:ℕ} (μ:YoungDiagram) (xs:List ℕ)
    (hm:22≤m) (even:m%2=0) (R:2*r≤3*m+4) (area:μ.card=(staircase m).card+2*r)
    (wide:2*m-1≤x) (bound:x≤3*m+5) (rows:μ.rowLens=x::y::xs) (other:∀v∈y::xs,v≤2):
    let k:=2*((m-2)/4);let a:=min x (triangle k);let t:=triangle k-a
    let B:=slimBottom (w:=xs.length) a 0 (t+r)
    let ds:=hookPalette k m r
    2*k-1≤a ∧ t+r≤xs.length ∧ ∃V:ℕ→Fin (xs.length+2)→ℕ,(∀c j,V c j≤1) ∧ Counts V 0 ds ∧
        ∀j,blockLoad V 0 ds.length j+B j=slimCap x y xs j:=by
  let k:=2*((m-2)/4);let a:=min x (triangle k);let t:=triangle k-a
  let cap:=slimCap x y xs;let B:=slimBottom (w:=xs.length) a 0 (t+r)
  let z:=fun j=>cap j-B j;let ds:=hookPalette k m r
  have K:10≤k ∧ k%2=0 ∧ 2*k+2≤m ∧ m≤2*k+4 ∧ 2*k≤triangle k ∧
      3*m+5≤triangle k+(2*m-2*k-2) ∧ 2*triangle k+3*m+5≤triangle m:=hook_cut_budget hm even
  obtain ⟨kh,ke,kl,_,ks,kcap,karea⟩:=K
  have card:triangle m=(staircase m).card:=by rw [staircase_card];rfl
  have large:11*m≤(staircase m).card:=by
    rw [staircase_card];have h:=Nat.mul_le_mul_right m (by omega:22≤m+1);rw [Nat.mul_comm (m+1) m] at h;omega
  have amax:a≤x:=min_le_left ..;have ab:a≤triangle k:=min_le_right ..
  have abox:a+t=triangle k:=by dsimp only [t];omega
  have amin:2*k-1≤a:=le_min (by omega) (by omega)
  have sumrows:(x::y::xs).sum=μ.card:=rows ▸ μ.sum_rowLens_eq_card
  have yb:y≤2:=other _ (by simp)
  have tailB:∀v∈xs,v≤2:=fun v h=>other v (List.mem_cons_of_mem _ h)
  have fit:t+r≤xs.length:=by
    have H:=sum_le_slot_bound 2 xs tailB
    simp only [List.sum_cons] at sumrows
    by_cases small:x≤triangle k
    · have eq:a=x:=min_eq_left small;omega
    · have eq:a=triangle k:=min_eq_right (by omega);omega
  have pos(j:Fin xs.length):0<xs.get j:=μ.pos_of_mem_rowLens _
    (by rw [rows];exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (xs.get_mem j)))
  have capOK(j):B j≤cap j:=slim_bottom_fit (t+r) a 0 x y xs.get amax (Nat.zero_le _) pos j
  have massC:(∑j,cap j)=μ.card:=by
    rw [←List.sum_ofFn,show List.ofFn cap=μ.rowLens by simp [cap,slimCap,List.ofFn_succ,rows],μ.sum_rowLens_eq_card]
  have massB:(∑j,B j)=triangle k+r:=by
    simp only [B,slimBottom,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,slim_short_mass fit,Nat.zero_add]
    omega
  have add:(∑j,z j)+(∑j,B j)=∑j,cap j:=by
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro j _;exact Nat.sub_add_cancel (capOK j)
  have M:(∑j,z j)=(staircase m).card+r-triangle k:=by rw [massC,area,massB] at add;omega
  obtain ⟨len,tot,weights⟩:=hook_palette (k:=k) (r:=r) hm (by omega) kl ke even R
  rw [card] at tot
  have F:(hookPalette k m r).sum=(staircase m).card+r-triangle k:=by omega
  have first:z 0=x-a:=rfl
  have fbound:z 0≤(hookPalette k m r).length:=by
    by_cases small:x≤triangle k
    · have eq:a=x:=min_eq_left small;omega
    · have eq:a=triangle k:=min_eq_right (by omega);omega
  have tail(j:Fin (xs.length+1)):z j.succ≤2:=by
    refine (Nat.sub_le _ _).trans ?_;change (Fin.cases y xs.get j)≤2
    exact Fin.cases yb (fun i=>tailB _ (xs.get_mem i)) j
  obtain ⟨V,bits,C,all⟩:=edge_slot_colours z ds (F.trans M.symm) fbound tail
    (fun v hv=>(weights v hv).1) (fun v hv=>by have A:=(weights v hv).2;change 2*v+z 0≤(hookPalette k m r).sum;omega)
  exact ⟨amin,fit,V,bits,C,fun j=> (congrArg (·+B j) (all j)).trans (Nat.sub_add_cancel (capOK j))⟩
#print axioms hook_actual_allocation
end
end KiwiLean.S0047.ColumnLR
