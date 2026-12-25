import KiwiLean.S0047.EnlargedTwistedHookComplete
import KiwiLean.S0047.EnlargedTwistedParameters
import KiwiLean.S0047.EnlargedAllWideActual
import KiwiLean.S0047.EnlargedZeroActual
/-! Honest arbitrary-height high hooks (and a two-wide variant of their
tail) in every large degree: either strip the two short arms directly,
or use the adaptive even cut. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR

theorem large_high_thin_at_index (n:ℕ) (hn:65≤n) (hm:22≤parityIndex n)
    (μ:YoungDiagram) (V:Tableau n μ) (width:2*parityIndex n-1≤μ.rowLen 0)
    (thin:μ.rowLen 1≤2) (height:5≤μ.colLen 0):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  let m:=parityIndex n;let r:=armRadius n
  have len:5≤μ.rowLens.length:=by rwa [YoungDiagram.length_rowLens]
  obtain ⟨a,b,c,d,e,l,rows⟩:=first_five_of_length _ len
  have ha:μ.rowLen 0=a:=by
    have H:=YoungDiagram.get_rowLens (μ:=μ) (i:=0) (h:=by omega);simpa [rows] using H.symm
  have hb:μ.rowLen 1=b:=by
    have H:=YoungDiagram.get_rowLens (μ:=μ) (i:=1) (h:=by omega);simpa [rows] using H.symm
  have hc:μ.rowLen 2=c:=by
    have H:=YoungDiagram.get_rowLens (μ:=μ) (i:=2) (h:=by omega);simpa [rows] using H.symm
  have cp:0<c:=μ.pos_of_mem_rowLens _ (by simp [rows])
  by_cases zero:r=0
  · have Z:=large_zero_actual n hn zero
    have need:ExteriorRequired μ:=by unfold ExteriorRequired;omega
    obtain ⟨s,t⟩:=Z.double_required μ V need
    rintro (_|_) <;>assumption
  by_cases room:2+2*r≤μ.rowLen 0
  · obtain ⟨s,t⟩:=large_wide_actual n hn (by omega:0<r) μ V (by omega) room (Or.inl (by omega))
    rintro (_|_) <;>assumption
  have raw:=index_radius_window hn
  change (m%2=1→2*r<m+1)∧(m%2=0→2*r<3*m+6) at raw
  change 22≤m at hm
  change 2*m-1≤μ.rowLen 0 at width
  have even:m%2=0:=by by_contra! h;have X:=raw.1 (by omega);omega
  have R:2*r≤3*m+4:=by have X:=raw.2 even;omega
  have area:μ.card=(staircase m).card+2*r:=by
    have H:μ.card=n:=by simpa using (Fintype.card_congr V).symm
    rw [H,staircase_card];exact index_decomposition hn
  have sorted:=μ.rowLens_sorted.pairwise
  rw [rows] at sorted
  have other:∀v∈b::c::d::e::l,v≤2:=by
    intro v hv;rcases List.mem_cons.mp hv with h|h
    · omega
    · have X:=(List.pairwise_cons.mp sorted.of_cons).1 _ h;omega
  have H:=both_of_high_thin_tail μ (c::d::e::l) hm even (by omega:0<r) R area (by omega) (by omega) rows other
  exact fun p=>(H p).2 _ (largeTableau n hn) V

#print axioms large_high_thin_at_index
end
end KiwiLean.S0047
