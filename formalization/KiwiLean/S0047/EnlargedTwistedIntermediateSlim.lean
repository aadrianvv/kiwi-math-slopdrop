import KiwiLean.S0047.EnlargedTwistedSlimActual
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Contraction Finset
open scoped BigOperators

def SlimBudget (m r : ℕ) : Prop :=
    5*(r+2)≤(staircase m).card+2*r ∧
    2*(2*m-1+r)≤(staircase m).card+r-3 ∧
    5*(m+r/2+r%2)≤(staircase m).card+r-3

theorem intermediate_slim_slot_count {m r:ℕ} (μ:YoungDiagram) (budget:SlimBudget m r)
    (area:μ.card=(staircase m).card+2*r) (width:μ.rowLen 0≤5):
    r+2≤μ.rowLens.length:=by
  have B:=sum_le_slot_bound 5 μ.rowLens fun x hx=>by
    obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp hx
    rw [YoungDiagram.get_rowLens] at eq
    exact eq ▸ ((μ.rowLen_anti 0 i (Nat.zero_le _)).trans width)
  have A:=budget.1
  rw [YoungDiagram.sum_rowLens_eq_card,area] at B
  omega

theorem intermediate_slim_palette_budget {K m r:ℕ} (hm:10≤m) (budget:SlimBudget m r) (Khi:K≤5):
    (slimPalette K m r).sum=(staircase m).card+r-3 ∧ 
    ∀v∈slimPalette K m r,v*K≤(staircase m).card+r-3:=by
  obtain ⟨_,two,five⟩:=budget
  let l:=m-4
  have E:2+l+2=m:=by dsimp only [l];omega
  have A:triangle m=triangle (2+l)+(2+l+1)+(2+l+2):=by
    rw [←E,show 2+l+2=2+l+1+1 by omega,triangle_succ,triangle_succ]
  have M:=Demand.middle_mass 2 l
  have card:(staircase m).card=triangle m:=by rw [staircase_card];rfl
  change _+(3:ℕ)=_ at M
  constructor
  · rw [slimPalette,List.sum_append,card]
    dsimp only [slimHead]
    split_ifs <;>simp only [List.sum_cons,List.sum_nil,Nat.add_zero] <;>change _+ (Demand.middle 2 l).sum=_ <;>omega
  · intro v hv
    have B:v∈slimHead K m r ∨ v∈Demand.middle 2 l:=List.mem_append.mp hv
    by_cases he:K=2
    · subst K
      have bound:v≤2*m-1+r:=by
        rcases B with t|t
        · have eq:v=2*m-1+r:=by simpa [slimHead] using t
          exact eq.le
        · have V:=Demand.middle_bounds 2 l v t;omega
      exact (Nat.mul_le_mul_right 2 bound).trans (by omega)
    · have bound:v≤m+r/2+r%2:=by
        rcases B with t|t
        · have eq:v=m+r/2-1 ∨ v=m+r/2+r%2:=by simpa [slimHead,he] using t
          omega
        · have V:=Demand.middle_bounds 2 l v t;omega
      exact (Nat.mul_le_mul bound Khi).trans (by omega)
theorem intermediate_slim_true_allocation {m r x y:ℕ} (μ:YoungDiagram) (xs:List ℕ)
    (hm:10≤m) (budget:SlimBudget m r) (area:μ.card=(staircase m).card+2*r)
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
  have K:=intermediate_slim_slot_count μ budget area (head ▸ h5)
  rw [rows] at K
  simp only [List.length_cons] at K
  have fit:r≤xs.length:=by omega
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
  obtain ⟨total,dense⟩:=intermediate_slim_palette_budget hm budget h5
  obtain ⟨V,bits,C,all⟩:=uniform_slot_colours (K:=x) (by omega) z ds (total.trans M.symm)
    (fun j=>(Nat.sub_le _ _).trans (bounded j)) (fun v hv=>(dense v hv).trans_eq total.symm)
  exact ⟨fit,V,bits,C,fun j=> (congrArg (·+B j) (all j)).trans (Nat.sub_add_cancel (capOK j))⟩
theorem both_of_intermediate_narrow_rows {m r x y:ℕ} (μ:YoungDiagram) (xs:List ℕ)
    (hm:10≤m) (rpos:0<r) (budget:SlimBudget m r) (area:μ.card=(staircase m).card+2*r)
    (h2:2≤x) (h5:x≤5) (rows:μ.rowLens=x::y::xs) (head:x=μ.rowLen 0):
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ:=by
  obtain ⟨rfit,V,bits,C,all⟩:=intermediate_slim_true_allocation μ xs hm budget area h2 h5 rows head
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
#print axioms both_of_intermediate_narrow_rows
end
end KiwiLean.S0047.ColumnLR
