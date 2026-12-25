import KiwiLean.S0047.EnlargedTwistedIntermediateCutCheck
import KiwiLean.S0047.EnlargedAdaptiveClippedArea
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

theorem exact_slot_colours {w:ℕ} (z:Fin w→ℕ) (ds:List ℕ)
    (balance:ds.sum=∑j,z j)
    (rank:∀Q:Finset (Fin ds.length),(∑i∈Q,ds.get i)≤∑j,min (z j) Q.card):
    ∃V:ℕ→Fin w→ℕ,(∀c j,V c j≤1) ∧ Counts V 0 ds ∧ (∀j,blockLoad V 0 ds.length j=z j):=by
  let zero:Fin 0→ℕ:=fun _=>0
  obtain ⟨_,H,_,row,bound,loads⟩:=NarrowGate.fill_gates zero ds.get z (fun _=>0)
    (by simpa only [Finset.univ_eq_empty,Finset.sum_empty,Nat.zero_add] using (Demand.sum_get ds).trans balance)
    (fun P Q=>by simpa [zero] using rank Q)
  have col (j:Fin w):(H j).card=z j:=by
    have e:=bound j
    have h:=loads j
    omega
  let V:=fun c (j:Fin w)=>bitsOf H c j.succ
  refine ⟨V,fun c j=>bits_bound H c j.succ,counted V 0 ds ?_,fun j=>(bits_total_succ H j).trans (col j)⟩
  intro i
  have B:=bits_mass H i
  rw [Fin.sum_univ_succ,bits_zero,Nat.zero_add] at B
  simpa only [V,Nat.zero_add] using B.trans (row i)


/-- The area and partition-capacity cuts with the first reserved column
kept literal rather than averaged away. -/
def SharpSlimBudget (m r K:ℕ) : Prop :=
  K*(r+2)≤(staircase m).card+2*r ∧
  ∀ t:ℕ,t≤K→ exactCutBound (slimPalette K m r) t≤
    min t (K-slimA K)+Adaptive.concentrated K t
      ((staircase m).card+r-3-(K-slimA K))

lemma slim_palette_mass {K m r:ℕ} (hm:10≤m):
    (slimPalette K m r).sum=(staircase m).card+r-3:=by
  let l:=m-4
  have E:2+l+2=m:=by dsimp only [l];omega
  have A:triangle m=triangle (2+l)+(2+l+1)+(2+l+2):=by
    rw [←E,show 2+l+2=2+l+1+1 by omega,triangle_succ,triangle_succ]
  have M:=Demand.middle_mass 2 l
  have card:(staircase m).card=triangle m:=by rw [staircase_card];rfl
  change _+(3:ℕ)=_ at M
  rw [slimPalette,List.sum_append,card]
  dsimp only [slimHead]
  split_ifs <;>simp only [List.sum_cons,List.sum_nil,Nat.add_zero] <;>change _+ (Demand.middle 2 l).sum=_ <;>omega

theorem sharp_slim_true_allocation {m r x y:ℕ} (μ:YoungDiagram) (xs:List ℕ)
    (hm:10≤m) (budget:SharpSlimBudget m r x) (area:μ.card=(staircase m).card+2*r)
    (h2:2≤x) (h5:x≤5) (rows:μ.rowLens=x::y::xs) (head:x=μ.rowLen 0):
    let B:=slimBottom (w:=xs.length) (slimA x) (slimB x) r
    let ds:=slimPalette x m r
    r≤xs.length ∧ ∃V:ℕ→Fin (xs.length+2)→ℕ,(∀c j,V c j≤1) ∧ Counts V 0 ds ∧
        ∀j,blockLoad V 0 ds.length j+B j=slimCap x y xs j:=by
  let cap:=slimCap x y xs
  let a:=slimA x;let b:=slimB x
  let B:=slimBottom (w:=xs.length) a b r
  let z:=fun j=>cap j-B j
  let ds:=slimPalette x m r
  have L:=sum_le_slot_bound x μ.rowLens fun v hv=>by
    obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp hv
    rw [YoungDiagram.get_rowLens] at eq
    exact eq ▸ (head.symm ▸ μ.rowLen_anti 0 i (Nat.zero_le _))
  rw [μ.sum_rowLens_eq_card,area,rows] at L
  simp only [List.length_cons] at L
  have fit:r≤xs.length:=by
    have B:=budget.1
    have H:x*(r+2)≤x*(xs.length+2):=B.trans (by simpa only [Nat.mul_comm,Nat.add_assoc] using L)
    have H':r+2≤xs.length+2:=Nat.le_of_mul_le_mul_left H (by omega)
    omega
  have xy:0<y:=μ.pos_of_mem_rowLens _ (by simp [rows])
  have fitA:a≤x:=by dsimp [a,slimA];split_ifs <;>omega
  have fitB:b≤y:=by dsimp [b,slimB];split_ifs <;>omega
  have massAB:a+b=3:=by dsimp [a,b,slimA,slimB];split_ifs <;>decide
  have tpos(j:Fin xs.length):0<xs.get j:=μ.pos_of_mem_rowLens _
    (by rw [rows];exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (xs.get_mem j)))
  have capOK(j):B j≤cap j:=slim_bottom_fit r a b x y xs.get fitA fitB tpos j
  have capList:List.ofFn cap=μ.rowLens:=by simp [cap,slimCap,List.ofFn_succ,rows]
  have bounded(j):cap j≤x:=by
    obtain ⟨i,hi,hi'⟩:=List.mem_iff_getElem.mp (show cap j∈μ.rowLens by rw [←capList];exact List.mem_ofFn.mpr ⟨j,rfl⟩)
    rw [YoungDiagram.get_rowLens] at hi'
    rw [←hi',head]
    exact μ.rowLen_anti 0 i (Nat.zero_le _)
  have massC:(∑j,cap j)=μ.card:=by rw [←List.sum_ofFn,capList,μ.sum_rowLens_eq_card]
  have massB:(∑j,B j)=3+r:=by
    simp only [B,slimBottom,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,slim_short_mass fit]
    omega
  have added:(∑j,z j)+(∑j,B j)=∑j,cap j:=by
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro j _;exact Nat.sub_add_cancel (capOK j)
  have M:(∑j,z j)=(staircase m).card+r-3:=by rw [massC,area,massB] at added;omega
  have total:=slim_palette_mass (K:=x) (r:=r) hm
  have first:z 0=x-slimA x:=rfl
  have tailmass:(∑j:Fin (xs.length+1),z j.succ)=(staircase m).card+r-3-(x-slimA x):=by
    rw [Fin.sum_univ_succ,first] at M;omega
  have rank (Q:Finset (Fin ds.length)):(∑i∈Q,ds.get i)≤∑j,min (z j) Q.card:=by
    by_cases small:Q.card≤x
    · have l:=Adaptive.clipped_area_bound (List.ofFn (fun j:Fin (xs.length+1)=>z j.succ))
        (q:=x) (t:=Q.card) (A:=(staircase m).card+r-3-(x-slimA x)) (by omega) small
        (fun v hv=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv;exact (Nat.sub_le _ _).trans (bounded i.succ))
        (by rw [List.sum_ofFn,tailmass])
      rw [List.map_ofFn,List.sum_ofFn] at l
      have H:=subset_exact_cut_bound ds Q
      have J:=budget.2 Q.card small
      change exactCutBound ds Q.card≤_ at J
      have L':Adaptive.concentrated x Q.card ((staircase m).card+r-3-(x-slimA x))≤
          ∑j:Fin (xs.length+1),min (z j.succ) Q.card:=by
        simpa only [Function.comp_apply,Nat.min_comm] using l
      have J':exactCutBound ds Q.card≤min (x-slimA x) Q.card+
          Adaptive.concentrated x Q.card ((staircase m).card+r-3-(x-slimA x)):=by
        simpa only [Nat.min_comm] using J
      rw [Fin.sum_univ_succ,first]
      exact H.trans (J'.trans (Nat.add_le_add_left L' _))
    · have Z:∀j,min (z j) Q.card=z j:=fun j=>min_eq_left ((Nat.sub_le _ _).trans ((bounded j).trans (by omega)))
      have E:(∑j,z j)=ds.sum:=M.trans total.symm
      simp only [Z,E,←Demand.sum_get ds]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
  obtain ⟨V,bits,C,all⟩:=exact_slot_colours z ds (total.trans M.symm) rank
  exact ⟨fit,V,bits,C,fun j=> (congrArg (·+B j) (all j)).trans (Nat.sub_add_cancel (capOK j))⟩
theorem both_of_sharp_narrow_rows {m r x y:ℕ} (μ:YoungDiagram) (xs:List ℕ)
    (hm:10≤m) (rpos:0<r) (budget:SharpSlimBudget m r x) (area:μ.card=(staircase m).card+2*r)
    (h2:2≤x) (h5:x≤5) (rows:μ.rowLens=x::y::xs) (head:x=μ.rowLen 0):
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ:=by
  obtain ⟨rfit,V,bits,C,all⟩:=sharp_slim_true_allocation μ xs hm budget area h2 h5 rows head
  let D:=m+r/2+r%2
  let e:=m+r/2-1
  let s:=1+r%2
  let ds:=Demand.middle 2 (m-4)
  have ep:2≤e:=by dsimp only [e];omega
  have high:e+s≤D:=by dsimp only [D,e,s];omega
  have fr:(ShortColumns.shape e s).transpose.colLen 0≤D:=by
    rw [YoungDiagram.colLen_transpose,Balance.short_rowLen];simp;omega
  have room:(enlarged m (r/2) s (by omega) (by dsimp [s];omega)).colLen 0≤D:=by
    rw [enlarged_colLen];simp [enlargedHeight,D,s];omega
  have mid (o:ℕ) (X:Counts V o ds): Within D 2 (m-2)
      (middleSource (columnShape []) 2 (m-4)) (layout (blockLoad V o ds.length)):=by
    have H:=standalone_middle (D:=D) (by decide:2≤2) V bits (m-4) o (by omega) (by dsimp only [D];omega) X
    simpa only [show 2+(m-4)=m-2 by omega,ds] using H
  have a3:slimA x+slimB x=3:=by dsimp [slimA,slimB];split_ifs <;>decide
  obtain ⟨botH,p,B⟩:=slim_bottom_type (D:=D) (by dsimp only [D];omega) rpos rfit a3
    (by dsimp [slimA];split_ifs <;>decide)
  let bot:=slimBottom (w:=xs.length) (slimA x) (slimB x) r
  let cap:=slimCap x y xs
  have literal:layout cap=μ.transpose:=slim_cap_eq μ xs rows
  by_cases narrow:x=2
  · have yes:(∑j,V 0 j)=2*m-1+r ∧ Counts V 1 ds:=by
      simpa only [slimPalette,slimHead,ite_eq_left narrow,List.cons_append,List.nil_append,Counts,ds] using C
    have tot:2*m-1+r=2*e+s:=by dsimp only [e,s];omega
    have flat:layout (V 0)=rect 1 (2*e+s):=by rw [layout_ones _ (bits 0),yes.1,tot]
    obtain ⟨u,T⟩:=top_pair_one_row (D:=D) ep (by dsimp [s];omega:s=1 ∨ s=2) fr
    rw [←flat] at T
    have small:(layout (V 0)).colLen 0<slimA x:=by
      rw [flat,rect_col,ite_eq_left (show 0<2*e+s by omega),show slimA x=2 from ite_eq_left narrow];decide
    have H:=slim_join (m:=m) (b:=r/2) (s:=s) (by omega) (by dsimp [s];omega) room
      (V 0) (blockLoad V 1 ds.length) bot T (mid 1 yes.2) p B small botH
    have eq:(fun j=>V 0 j+blockLoad V 1 ds.length j+bot j)=cap:=by
      funext j
      have E:=all j
      have len:(slimPalette x m r).length=1+ds.length:=by simp [slimPalette,slimHead,narrow,ds,Nat.add_comm]
      rw [len,block_append] at E
      simpa only [blockLoad,sum_range_one,Nat.zero_add,bot,cap] using E
    rw [eq,literal,YoungDiagram.transpose_transpose] at H
    exact H
  · have yes:(∑j,V 0 j)=e ∧ (∑j,V 1 j)=e+s ∧ Counts V 2 ds:=by
      have er:m+r/2+r%2=e+s:=by dsimp only [e,s];omega
      simpa only [slimPalette,slimHead,ite_eq_right narrow,List.cons_append,List.nil_append,Counts,e,ds,←er] using C
    obtain ⟨upper,T⟩:=top_pair_two_rows (D:=D) ep (by dsimp [s];omega) high (V 0) (V 1)
      (bits 0) (bits 1) yes.1 yes.2.1
    have small:(layout (fun j=>V 0 j+V 1 j)).colLen 0<slimA x:=by
      have A:slimA x=3:=ite_eq_right narrow
      omega
    have H:=slim_join (m:=m) (b:=r/2) (s:=s) (by omega) (by dsimp [s];omega) room
      (fun j=>V 0 j+V 1 j) (blockLoad V 2 ds.length) bot T (mid 2 yes.2.2) p B small botH
    have eq:(fun j=>(V 0 j+V 1 j)+blockLoad V 2 ds.length j+bot j)=cap:=by
      funext j
      have E:=all j
      have len:(slimPalette x m r).length=2+ds.length:=by simp [slimPalette,slimHead,narrow,ds,Nat.add_comm];omega
      rw [len,block_append] at E
      simpa only [blockLoad,sum_range_succ,sum_range_zero,sum_range_one,Nat.zero_add,Nat.add_zero,bot,cap] using E
    rw [eq,literal,YoungDiagram.transpose_transpose] at H
    exact H

#print axioms both_of_sharp_narrow_rows
end
end KiwiLean.S0047.ColumnLR
