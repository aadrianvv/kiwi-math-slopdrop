import KiwiLean.S0047.EnlargedTwistedLowComplete
import KiwiLean.S0047.EnlargedTwistedParameters
import KiwiLean.S0047.EnlargedEveryDense
import KiwiLean.S0047.EnlargedZeroActual
/-! Genuine multiplicities at the prescribed large source in the low-four-rows,
intermediate-width range. No free local tableau, character table, cutoff assertion or
generic Schur positivity hypothesis occurs in the endpoint. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR

theorem large_low_midwidth_at_index (n:ℕ) (hn:65≤n) (hm:22≤parityIndex n)
    (μ:YoungDiagram) (V:Tableau n μ) (six:6≤μ.rowLen 0) (fit:μ.rowLen 0≤2*parityIndex n-2)
    (low:(μ.rowLens.take 4).sum≤2*parityIndex n+3):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  obtain ⟨R,A,h₂,h₃,q,q₅,l,rows,pos⟩:=literal_low_parameters hn hm μ V low
  by_cases zero:armRadius n=0
  · have height:5≤μ.colLen 0:=by
      rw [←YoungDiagram.length_rowLens,rows]
      simp
    have needed:ExteriorRequired μ:=by unfold ExteriorRequired;omega
    obtain ⟨s,a⟩:=(large_zero_actual n hn zero).double_required μ V needed
    rintro (_|_) <;>assumption
  · have H:=both_of_small_four_rows μ hm (by omega:0<armRadius n) R A low l rows six fit pos
    intro p
    exact (H p).2 _ (largeTableau n hn) V

theorem large_low_midwidth (n:ℕ) (hn:275≤n)
    (μ:YoungDiagram) (V:Tableau n μ) (six:6≤μ.rowLen 0) (fit:μ.rowLen 0≤2*parityIndex n-2)
    (low:(μ.rowLens.take 4).sum≤2*parityIndex n+3):
    ∀p,0<signedMultiplicity (largeTableau n (by omega)) V p:=
  large_low_midwidth_at_index n (by omega) (index_ge_twenty_two hn) μ V six fit low

#print axioms large_low_midwidth
end
end KiwiLean.S0047
