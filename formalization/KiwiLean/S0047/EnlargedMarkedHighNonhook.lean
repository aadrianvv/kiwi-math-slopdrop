import KiwiLean.S0047.EnlargedMarkedHighProfile
/-! Remove the column-list parameters from the actual high-four-row result.
Regularity here is literal membership of the two indicated cells of the target. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.UniversalTensorSquare

lemma leading_two_columns (μ:YoungDiagram) (H:2≤μ.rowLen 0) :
    ∃v:List ℕ,μ.transpose.rowLens=μ.colLen 0::μ.colLen 1::v:=by
  obtain ⟨k,E⟩:=Nat.exists_eq_add_of_le H
  use (List.range k).map fun i=>μ.colLen (2+i)
  rw [←true_columns,E,List.range_add,List.map_append,List.map_map]
  rfl

theorem large_nonhook_high_at_index (n:ℕ) (hn:65≤n) (hm:22≤parityIndex n)
    (μ:YoungDiagram) (V:Tableau n μ) (H:(2,0)∈μ) (N:(1,1)∈μ)
    (W:2*parityIndex n+4≤rowPrefix μ 4):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  have P:3≤μ.colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp H
  have Q:2≤μ.colLen 1:=YoungDiagram.mem_iff_lt_colLen.mp N
  have R:1<μ.rowLen 1:=YoungDiagram.mem_iff_lt_rowLen.mp N
  obtain ⟨v,C⟩:=leading_two_columns μ (R.trans_le (μ.rowLen_anti 0 1 (by decide)))
  apply large_high_profile n hn hm μ V (μ.colLen 0-3) (μ.colLen 1-2) v _ W
  simpa only [Nat.sub_add_cancel P,Nat.sub_add_cancel Q] using C

theorem large_nonhook_high (n:ℕ) (hn:275≤n) (μ:YoungDiagram)
    (V:Tableau n μ) (H:(2,0)∈μ) (N:(1,1)∈μ)
    (W:2*parityIndex n+4≤rowPrefix μ 4):
    ∀p,0<signedMultiplicity (largeTableau n (by omega)) V p:=
  large_nonhook_high_at_index n (by omega) (index_ge_twenty_two hn) μ V H N W
#print axioms large_nonhook_high
end
end KiwiLean.S0047.Marked
