import KiwiLean.S0047.EnlargedTwistedLastNarrowCount
import KiwiLean.S0047.EnlargedTwistedDeepCutLocal
import KiwiLean.S0047.EnlargedTwistedDeepNarrow
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Contraction Finset
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem last_narrow_numeric {r t:ℕ}(rr:r=15∨r=16∨r=17)(t2:2≤t)(t5:t≤5):
    (exactCutBound (slimPalette 5 10 r) t≤
      min t (5-slimA 5)+min t (5-slimB 5)+r*min t (5-1)+
      Adaptive.concentrated 5 t ((staircase 10).card+r-3-(5-slimA 5)-(5-slimB 5)-r*(5-1))) ∧
    (∀ y:ℕ,0<y→y≤5→exactCutBound (slimPalette 5 10 r) t≤
      min t (5-slimA 5)+min t (y-slimB 5)+Adaptive.concentrated (5-1) (min t (5-1))
      ((staircase 10).card+r-3-(5-slimA 5)-(y-slimB 5))):=by
  constructor
  · rw [staircase_card]
    rcases rr with h|h|h <;> subst r <;> interval_cases t <;> decide +kernel
  · intro y yp y5
    rw [staircase_card]
    rcases rr with h|h|h <;> subst r <;> interval_cases t <;> interval_cases y <;> decide +kernel

theorem last_narrow_true_allocation {r y:ℕ} (μ:YoungDiagram) (xs:List ℕ)
    (rr:r=15∨r=16∨r=17) (area:μ.card=55+2*r)
    (rows:μ.rowLens=5::y::xs) (head:5=μ.rowLen 0)
    (g15:r=15→18≤xs.length+2)
    (g17:r=17→19≤xs.length+2 ∧ (xs.length+2=19→longCount xs.get≠16)):
    let B:=slimBottom (w:=xs.length) (slimA 5) (slimB 5) r
    let ds:=slimPalette 5 10 r
    r≤xs.length ∧ ∃V:ℕ→Fin (xs.length+2)→ℕ,(∀c j,V c j≤1) ∧ Counts V 0 ds ∧
        ∀j,blockLoad V 0 ds.length j+B j=slimCap 5 y xs j:=by
  let cap:=slimCap 5 y xs
  let a:=slimA 5;let b:=slimB 5
  let B:=slimBottom (w:=xs.length) a b r
  let z:=fun j=>cap j-B j
  let ds:=slimPalette 5 10 r
  have L:=sum_le_slot_bound 5 μ.rowLens fun v hv=>by
    obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp hv
    rw [YoungDiagram.get_rowLens] at eq
    exact eq ▸ (head.symm ▸ μ.rowLen_anti 0 i (Nat.zero_le _))
  rw [μ.sum_rowLens_eq_card,area,rows] at L
  simp only [List.length_cons] at L
  have fit:r≤xs.length:=by omega
  have hm:10≤(10:ℕ):=le_rfl
  have h2:2≤(5:ℕ):=by decide
  have xy:0<y:=μ.pos_of_mem_rowLens _ (by simp [rows])
  have fitA:a≤5:=by norm_num [a,slimA]
  have fitB:b≤y:=by norm_num [b,slimB]
  have massAB:a+b=3:=by norm_num [a,b,slimA,slimB]
  have tpos(j:Fin xs.length):0<xs.get j:=μ.pos_of_mem_rowLens _
    (by rw [rows];exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (xs.get_mem j)))
  have capOK(j):B j≤cap j:=slim_bottom_fit r a b 5 y xs.get fitA fitB tpos j
  have capList:List.ofFn cap=μ.rowLens:=by simp [cap,slimCap,List.ofFn_succ,rows]
  have bounded(j):cap j≤5:=by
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
  have stair:(staircase 10).card=55:=by rw [staircase_card]
  have M:(∑j,z j)=(staircase 10).card+r-3:=by rw [massC,area,massB] at added;omega
  have total:=slim_palette_mass (K:=5) (r:=r) hm
  have ordered:=μ.rowLens_sorted.pairwise
  rw [rows] at ordered
  have yK:y≤5:=(List.pairwise_cons.mp ordered).1 y (by simp)
  have tailY(j:Fin xs.length):xs.get j≤y:=(List.pairwise_cons.mp ordered.of_cons).1 _ (xs.get_mem j)
  have mono(i j:Fin xs.length)(hij:i<j):xs.get j≤xs.get i:=ordered.of_cons.of_cons.rel_get_of_lt hij
  have mass': (5-slimA 5)+(y-slimB 5)+(∑j:Fin xs.length,(xs.get j-slimShort r j))=(staircase 10).card+r-3:=by
    have H:=M
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at H
    change (5-slimA 5)+((y-slimB 5)+(∑j:Fin xs.length,(xs.get j-slimShort r j)))=_ at H
    omega
  have actualArea:5+y+(∑j:Fin xs.length,xs.get j)=55+2*r:=by
    rw [←List.sum_ofFn,List.ofFn_get]
    have H:=μ.sum_rowLens_eq_card
    rw [rows,area] at H
    simpa [List.sum_cons,Nat.add_assoc] using H
  have rank (Q:Finset (Fin ds.length)):(∑i∈Q,ds.get i)≤∑j,min (z j) Q.card:=by
    by_cases small:Q.card≤5
    · have H:=subset_exact_cut_bound ds Q
      by_cases qt:Q.card≤1
      · rcases Nat.eq_zero_or_pos Q.card with q0|q1
        · have e:Q=∅:=Finset.card_eq_zero.mp q0
          simp [e]
        · have e:Q.card=1:=by omega
          have J:=last_narrow_first_cut xs.get rr xy yK fit tpos (fun j=>(tailY j).trans yK) mono actualArea g15 g17
          have capBound:exactCutBound ds Q.card≤(if r=17 then 19 else 18):=by
            rw [e];change exactCutBound (slimPalette 5 10 r) 1≤_
            rcases rr with h|h|h <;> subst r <;> decide +kernel
          rw [Fin.sum_univ_succ,Fin.sum_univ_succ,e]
          change _≤min (5-3) 1+(min y 1+∑j:Fin xs.length,min (xs.get j-slimShort r j) 1)
          have Y:min y 1=1:=by omega
          rw [Y]
          simp only [Nat.min_comm] at J ⊢
          exact H.trans (capBound.trans (by omega))
      · have num:=last_narrow_numeric rr (t:=Q.card) (by omega) small
        have J:=deep_narrow_cut_of_local_bounds (m:=10) (r:=r) (K:=5) (y:=y) (t:=Q.card)
          xs.get h2 (by omega) fit xy yK small tpos tailY mono num.1 num.2 mass'
        rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
        change _ ≤ min (5-slimA 5) Q.card+(min (y-slimB 5) Q.card+
          ∑j:Fin xs.length,min (xs.get j-slimShort r j) Q.card)
        exact H.trans (by simpa only [Nat.min_comm,Nat.add_assoc] using J)
    · have Z:∀j,min (z j) Q.card=z j:=fun j=>min_eq_left ((Nat.sub_le _ _).trans ((bounded j).trans (by omega)))
      have E:(∑j,z j)=ds.sum:=M.trans total.symm
      simp only [Z,E,←Demand.sum_get ds]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
  obtain ⟨V,bits,C,all⟩:=exact_slot_colours z ds (total.trans M.symm) rank
  exact ⟨fit,V,bits,C,fun j=> (congrArg (·+B j) (all j)).trans (Nat.sub_add_cancel (capOK j))⟩
theorem both_of_last_narrow_regular {r y:ℕ} (μ:YoungDiagram) (xs:List ℕ)
    (rr:r=15∨r=16∨r=17) (area:μ.card=55+2*r)
    (rows:μ.rowLens=5::y::xs) (head:5=μ.rowLen 0)
    (g15:r=15→18≤xs.length+2)
    (g17:r=17→19≤xs.length+2 ∧ (xs.length+2=19→longCount xs.get≠16)):
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ:=by
  obtain ⟨rfit,V,bits,C,all⟩:=last_narrow_true_allocation μ xs rr area rows head g15 g17
  have rpos:0<r:=by omega
  let D:=10+r/2+r%2
  let e:=10+r/2-1
  let s:=1+r%2
  let ds:=Demand.middle 2 (10-4)
  have ep:2≤e:=by dsimp only [e];omega
  have high:e+s≤D:=by dsimp only [D,e,s];omega
  have room:(enlarged 10 (r/2) s (by omega) (by dsimp [s];omega)).colLen 0≤D:=by
    rw [enlarged_colLen];simp [enlargedHeight,D,s];omega
  have mid (o:ℕ) (X:Counts V o ds): Within D 2 (10-2)
      (middleSource (columnShape []) 2 (10-4)) (layout (blockLoad V o ds.length)):=by
    have H:=standalone_middle (D:=D) (by decide:2≤2) V bits (10-4) o (by omega) (by dsimp only [D];omega) X
    simpa only [show 2+(10-4)=10-2 by omega,ds] using H
  have a3:slimA 5+slimB 5=3:=by decide +kernel
  obtain ⟨botH,p,B⟩:=slim_bottom_type (D:=D) (by dsimp only [D];omega) rpos rfit a3
    (by decide +kernel)
  let bot:=slimBottom (w:=xs.length) (slimA 5) (slimB 5) r
  let cap:=slimCap 5 y xs
  have literal:layout cap=μ.transpose:=slim_cap_eq μ xs rows
  have narrow:¬(5:ℕ)=2:=by decide
  have yes:(∑j,V 0 j)=e ∧ (∑j,V 1 j)=e+s ∧ Counts V 2 ds:=by
    have er:10+r/2+r%2=e+s:=by dsimp only [e,s];omega
    simpa only [slimPalette,slimHead,ite_eq_right narrow,List.cons_append,List.nil_append,Counts,e,ds,←er] using C
  obtain ⟨upper,T⟩:=top_pair_two_rows (D:=D) ep (by dsimp [s];omega) high (V 0) (V 1)
    (bits 0) (bits 1) yes.1 yes.2.1
  have small:(layout (fun j=>V 0 j+V 1 j)).colLen 0<slimA 5:=by
    have A:slimA 5=3:=ite_eq_right narrow
    omega
  have H:=slim_join (m:=10) (b:=r/2) (s:=s) (by omega) (by dsimp [s];omega) room
    (fun j=>V 0 j+V 1 j) (blockLoad V 2 ds.length) bot T (mid 2 yes.2.2) p B small botH
  have eq:(fun j=>(V 0 j+V 1 j)+blockLoad V 2 ds.length j+bot j)=cap:=by
    funext j
    have E:=all j
    have len:(slimPalette 5 10 r).length=2+ds.length:=by simp [slimPalette,slimHead,narrow,ds,Nat.add_comm];omega
    rw [len,block_append] at E
    simpa only [blockLoad,sum_range_succ,sum_range_zero,sum_range_one,Nat.zero_add,Nat.add_zero,bot,cap] using E
  rw [eq,literal,YoungDiagram.transpose_transpose] at H
  exact H



#print axioms both_of_last_narrow_regular
end
end KiwiLean.S0047.ColumnLR
