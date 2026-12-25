import KiwiLean.S0047.EnlargedTwistedEdgeComplete
import KiwiLean.S0047.EnlargedTwistedLowActual
import KiwiLean.S0047.EnlargedTwistedOddEdge
import KiwiLean.S0047.EnlargedTwistedSlimActual
/-! All tableaux of width at least two in the low-four-row regime have
both actual swap signs at one and the same prescribed enlarged staircase.
No finite table or LR occurrence is an assumption. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR

theorem large_even_index_low_edge (n:ℕ) (hn:65≤n) (hm:22≤parityIndex n)
    (even:parityIndex n%2=0) (μ:YoungDiagram) (V:Tableau n μ)
    (edge:2*parityIndex n-1≤μ.rowLen 0) (low:(μ.rowLens.take 4).sum≤2*parityIndex n+3):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  obtain ⟨R,A,a,b,c,d,ys,rows,_⟩:=literal_low_parameters hn hm μ V low
  have P:0<a:=μ.pos_of_mem_rowLens _ (by simp [rows])
  have Q:0<b:=μ.pos_of_mem_rowLens _ (by simp [rows])
  have S:0<c:=μ.pos_of_mem_rowLens _ (by simp [rows])
  have W:μ.rowLen 0+(a+(b+c))≤2*parityIndex n+3:=by simpa [rows] using low
  have bound:μ.rowLen 0≤2*parityIndex n:=by omega
  have ya:a≤2:=by omega
  have sorted:=μ.rowLens_sorted.pairwise
  rw [rows] at sorted
  have other:∀v∈a::b::c::d::ys,v≤2:=by
    intro v hv;rcases List.mem_cons.mp hv with h|h
    · exact h ▸ ya
    · exact ((List.pairwise_cons.mp sorted.of_cons).1 _ h).trans ya
  by_cases zero:armRadius n=0
  · exact large_low_edge_of_room n hn hm μ V edge low (by omega)
  · have H:=both_of_even_edge μ (b::c::d::ys) hm even (by omega:0<armRadius n) R A (by omega) bound rows other
    exact fun p=>(H p).2 _ (largeTableau n hn) V

theorem large_low_all_at_index (n:ℕ) (hn:65≤n) (hm:22≤parityIndex n)
    (μ:YoungDiagram) (V:Tableau n μ) (width:2≤μ.rowLen 0) (low:(μ.rowLens.take 4).sum≤2*parityIndex n+3):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  by_cases narrow:μ.rowLen 0≤5
  · exact large_narrow_width_at_index n hn hm μ V width narrow
  by_cases ordinary:μ.rowLen 0≤2*parityIndex n-2
  · exact large_low_midwidth_at_index n hn hm μ V (by omega) ordinary low
  by_cases even:parityIndex n%2=0
  · exact large_even_index_low_edge n hn hm even μ V (by omega) low
  · exact large_odd_index_low_edge n hn hm (by omega) μ V (by omega) low

theorem large_low_all (n:ℕ) (hn:275≤n)
    (μ:YoungDiagram) (V:Tableau n μ) (width:2≤μ.rowLen 0) (low:(μ.rowLens.take 4).sum≤2*parityIndex n+3):
    ∀p,0<signedMultiplicity (largeTableau n (by omega)) V p:=
  large_low_all_at_index n (by omega) (index_ge_twenty_two hn) μ V width low
#print axioms large_low_all
end
end KiwiLean.S0047
