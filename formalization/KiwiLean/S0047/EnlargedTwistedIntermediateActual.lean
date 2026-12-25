import KiwiLean.S0047.EnlargedTwistedIntermediateComplete
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR
theorem intermediate_low_midwidth (n:ℕ) (hn:65≤n) (hm:IntermediateIndex (parityIndex n))
    (μ:YoungDiagram) (V:Tableau n μ) (six:6≤μ.rowLen 0) (fit:μ.rowLen 0≤2*parityIndex n-2)
    (low:(μ.rowLens.take 4).sum≤2*parityIndex n+3):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  have hm10 : 10≤parityIndex n := by unfold IntermediateIndex at hm; omega
  obtain ⟨R,A,h₂,h₃,q,q₅,l,rows,pos⟩:=literal_intermediate_low_parameters hn hm10 μ V low
  by_cases zero:armRadius n=0
  · have height:5≤μ.colLen 0:=by
      rw [←YoungDiagram.length_rowLens,rows]
      simp
    have needed:ExteriorRequired μ:=by unfold ExteriorRequired;omega
    obtain ⟨s,a⟩:=(large_zero_actual n hn zero).double_required μ V needed
    rintro (_|_) <;>assumption
  · have bounds:=index_radius_window hn
    have H:=both_of_intermediate_four_rows μ hm (by omega:0<armRadius n) bounds.1 bounds.2 A low l rows six fit pos
    intro p
    exact (H p).2 _ (largeTableau n hn) V


#print axioms intermediate_low_midwidth
end
end KiwiLean.S0047
