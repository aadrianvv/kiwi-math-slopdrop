import KiwiLean.S0047.EnlargedTwistedLastNarrowAllocation
import KiwiLean.S0047.EnlargedTwistedLastNarrowClassify
import KiwiLean.S0047.EnlargedLowAllIntermediate
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR ShortTail Shape

theorem actual_last_narrow (n:ℕ)(hn:65≤n)(μ:YoungDiagram)(V:Tableau n μ)
    (hm:parityIndex n=10)(width:μ.rowLen 0=5)(rad:15≤armRadius n):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  let r:=armRadius n
  have radUpper:=index_ten_window hn hm
  have rr:r=15∨r=16∨r=17:=by have up: r≤17:=radUpper.2;have lo:15≤r:=rad;omega
  have hm10 := parityIndex_ge_ten hn
  have K:=sum_le_slot_bound 5 (μ.rowLens.take 4) fun x hx=>by
    obtain ⟨i,hi,h⟩:=List.mem_iff_getElem.mp (List.mem_of_mem_take hx)
    rw [YoungDiagram.get_rowLens] at h
    exact h ▸ (width ▸ (μ.rowLen_anti 0 i (Nat.zero_le _)))
  have length:=List.length_take_le 4 μ.rowLens
  have W:(μ.rowLens.take 4).sum≤2*parityIndex n+3:=by omega
  obtain ⟨R,A,h₂,h₃,q,q₅,l,rows,_⟩:=literal_intermediate_low_parameters hn hm10 μ V W
  let xs:=h₃::q::q₅::l
  have rowsEq:μ.rowLens=5::h₂::xs:=by simpa only [width,xs] using rows
  have area:μ.card=55+2*r:=by rw [hm,staircase_card] at A;norm_num at A;exact A
  have sorted:=μ.rowLens_sorted.pairwise
  rw [rowsEq] at sorted
  have bound:∀v∈5::h₂::xs,1≤v ∧ v≤5:=by
    intro v hv
    have H:v∈μ.rowLens:=by rw [rowsEq];exact hv
    have pos:=μ.pos_of_mem_rowLens v H
    obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp H
    rw [YoungDiagram.get_rowLens] at eq
    exact ⟨by omega,eq ▸ (width ▸ μ.rowLen_anti 0 i (Nat.zero_le _))⟩
  have areaList:(5::h₂::xs).sum=55+2*r:=by rw [←rowsEq,μ.sum_rowLens_eq_card,area]
  have casesH:=classify_last_width_five rr xs sorted bound areaList
  have B:Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ:=by
    rcases casesH with good|⟨h,rows0⟩|⟨h,rows1⟩|⟨h,rows2⟩|⟨h,rows3⟩
    · exact both_of_last_narrow_regular μ xs rr area rowsEq width.symm good.1 good.2
    · simpa only [h] using last_width_case0 μ (rowsEq.trans rows0)
    · simpa only [h] using last_width_case1 μ (rowsEq.trans rows1)
    · simpa only [h] using last_width_case2 μ (rowsEq.trans rows2)
    · simpa only [h] using last_width_case3 μ (rowsEq.trans rows3)
  have E:largeDiagram n hn=enlarged 10 (r/2) (1+r%2) (by decide) (by omega):=by
    unfold largeDiagram
    congr 1
  have B':Both (largeDiagram n hn) μ:=E.symm ▸ B
  intro p
  exact (B' p).2 _ (largeTableau n hn) V

theorem all_low_four_midwidth_complete (n:ℕ) (hn:65≤n) (μ:YoungDiagram) (V:Tableau n μ)
    (two:2≤μ.rowLen 0) (fit:μ.rowLen 0≤2*parityIndex n-2)
    (low:(μ.rowLens.take 4).sum≤2*parityIndex n+3):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  by_cases E:parityIndex n=10∧μ.rowLen 0=5∧15≤armRadius n
  · exact actual_last_narrow n hn μ V E.1 E.2.1 E.2.2
  · exact all_low_four_midwidth n hn μ V two fit low E

#print axioms actual_last_narrow
#print axioms all_low_four_midwidth_complete
end
end KiwiLean.S0047
