import KiwiLean.S0047.EnlargedDepthFourComplete
import KiwiLean.S0047.EnlargedDepthFourNumericsRest
import KiwiLean.S0047.EnlargedTwistedParameters
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR ShortTail

theorem all_large_depth_four_high (n:ℕ) (hn:65≤n) (μ:YoungDiagram)(V:Tableau n μ)
    (hm:parityIndex n=10∨parityIndex n=12) (hp:0<armRadius n)
    (ht:5≤μ.colLen 0) (W3:(μ.rowLens.take 3).sum≤2*parityIndex n-2)
    (W4:2*parityIndex n+4≤(μ.rowLens.take 4).sum):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  have num:μ.card=n:=by simpa using (Fintype.card_congr V).symm
  have area:μ.card=(staircase (parityIndex n)).card+2*armRadius n:=by
    rw [num,staircase_card];exact index_decomposition hn
  have len:5≤μ.rowLens.length:=by rwa [YoungDiagram.length_rowLens]
  obtain ⟨f,b,c,q,v,l,rows⟩:=first_five_of_length _ len
  have pos:0<v:=μ.pos_of_mem_rowLens v (by simp [rows])
  have w3:f+b+c≤2*parityIndex n-2:=by simpa [rows,Nat.add_assoc] using W3
  have w4:2*parityIndex n+4≤f+b+c+q:=by simpa [rows,Nat.add_assoc] using W4
  have sorted:=μ.rowLens_sorted.pairwise
  rw [rows] at sorted
  have bf:b≤f:=(List.pairwise_cons.mp sorted).1 _ (by simp)
  have cb:c≤b:=(List.pairwise_cons.mp sorted.of_cons).1 _ (by simp)
  have qc:q≤c:=(List.pairwise_cons.mp sorted.of_cons.of_cons).1 _ (by simp)
  have six:6≤f:=by omega
  have bounds:=index_radius_window hn
  have H:=bounds.2 (by rcases hm with h|h <;> simp [h])
  have C:=depth_four_check _ _ hm hp H
  have B:=both_of_depth_four_rows μ hm C area w3 w4 l rows six pos
  intro p
  exact (B p).2 _ (largeTableau n hn) V

#print axioms all_large_depth_four_high
end
end KiwiLean.S0047
