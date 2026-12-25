import KiwiLean.S0047.EnlargedAllWideActual
import KiwiLean.S0047.EnlargedZeroActual
import KiwiLean.S0047.EnlargedTwistedParameters
/-! For the large-width edge of the low-four-row regime, the old honest
two-arm transfer already works at every odd index. In particular its
near-hook exceptional packing case does not require another LR packet. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR

theorem large_low_edge_of_room (n:ℕ) (hn:65≤n) (hm:22≤parityIndex n)
    (μ:YoungDiagram) (V:Tableau n μ) (edge:2*parityIndex n-1≤μ.rowLen 0)
    (low:(μ.rowLens.take 4).sum≤2*parityIndex n+3)
    (room:2+2*armRadius n≤μ.rowLen 0):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  obtain ⟨_,_,a,b,c,d,ys,rows,_⟩:=literal_low_parameters hn hm μ V low
  have len:4<μ.rowLens.length:=by simp [rows]
  have r1:μ.rowLen 1=a:=by
    have H:=YoungDiagram.get_rowLens (μ:=μ) (i:=1) (h:=by omega)
    simpa [rows] using H.symm
  have r2:μ.rowLen 2=b:=by
    have H:=YoungDiagram.get_rowLens (μ:=μ) (i:=2) (h:=by omega)
    simpa [rows] using H.symm
  have posb:0<b:=μ.pos_of_mem_rowLens _ (by simp [rows])
  have posc:0<c:=μ.pos_of_mem_rowLens _ (by simp [rows])
  have W:μ.rowLen 0+(a+(b+c))≤2*parityIndex n+3:=by simpa [rows] using low
  have small:μ.rowLen 1≤2:=by omega
  by_cases zero:armRadius n=0
  · have height:5≤μ.colLen 0:=by rwa [←YoungDiagram.length_rowLens]
    have need:ExteriorRequired μ:=by unfold ExteriorRequired;omega
    obtain ⟨s,t⟩:=(large_zero_actual n hn zero).double_required μ V need
    rintro (_|_) <;>assumption
  · obtain ⟨s,t⟩:=large_wide_actual n hn (by omega) μ V (by omega) room (Or.inl (by omega))
    rintro (_|_) <;>assumption

theorem large_odd_index_low_edge (n:ℕ) (hn:65≤n) (hm:22≤parityIndex n)
    (odd:parityIndex n%2=1) (μ:YoungDiagram) (V:Tableau n μ)
    (edge:2*parityIndex n-1≤μ.rowLen 0) (low:(μ.rowLens.take 4).sum≤2*parityIndex n+3):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  have B:2*armRadius n<parityIndex n+1:=(index_radius_window hn).1 odd
  exact large_low_edge_of_room n hn hm μ V edge low (by omega)
#print axioms large_odd_index_low_edge
end
end KiwiLean.S0047
