import KiwiLean.S0047.EnlargedTwistedIntermediateSlimActual
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR
theorem narrow_width_of_budget (n:ℕ) (hn:65≤n) (budget:SlimBudget (parityIndex n) (armRadius n))
    (μ:YoungDiagram) (V:Tableau n μ) (two:2≤μ.rowLen 0) (five:μ.rowLen 0≤5):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  have hm10 := parityIndex_ge_ten hn
  have K:=sum_le_slot_bound 5 (μ.rowLens.take 4) fun x hx=>by
    obtain ⟨i,hi,h⟩:=List.mem_iff_getElem.mp (List.mem_of_mem_take hx)
    rw [YoungDiagram.get_rowLens] at h
    exact h ▸ ((μ.rowLen_anti 0 i (Nat.zero_le _)).trans five)
  have length:=List.length_take_le 4 μ.rowLens
  have W:(μ.rowLens.take 4).sum≤2*parityIndex n+3:=by omega
  obtain ⟨R,A,h₂,h₃,q,q₅,l,rows,_⟩:=literal_intermediate_low_parameters hn hm10 μ V W
  by_cases zero:armRadius n=0
  · have height:5≤μ.colLen 0:=by
      rw [←YoungDiagram.length_rowLens,rows];simp
    have needed:ExteriorRequired μ:=by unfold ExteriorRequired;omega
    obtain ⟨s,a⟩:=(large_zero_actual n hn zero).double_required μ V needed
    rintro (_|_) <;>assumption
  · have H:=both_of_intermediate_narrow_rows μ (h₃::q::q₅::l) hm10 (by omega:0<armRadius n)
      budget A two five rows rfl
    intro p
    exact (H p).2 _ (largeTableau n hn) V


theorem extra_narrow_width (n:ℕ) (hn:65≤n)
    (indices:(parityIndex n=11 ∧ armRadius n≤4) ∨
      (parityIndex n=12 ∧ (armRadius n≤8 ∨ armRadius n=10)) ∨
      (parityIndex n=14 ∧ armRadius n≤20))
    (μ:YoungDiagram) (V:Tableau n μ) (two:2≤μ.rowLen 0) (five:μ.rowLen 0≤5):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  apply narrow_width_of_budget n hn _ μ V two five
  obtain ⟨index,bound⟩|⟨index,bound⟩|⟨index,bound⟩:=indices <;>
    unfold SlimBudget <;> rw [index,staircase_card] <;> norm_num <;> omega

#print axioms extra_narrow_width
end
end KiwiLean.S0047
