import KiwiLean.S0047.EnlargedAdaptivePrefixBreak
import KiwiLean.S0047.EnlargedAdaptiveRealize
import KiwiLean.S0047.LargeWitness
/-! Unconditional signed occurrence from a verified numeric cut at the
actual last column. This form does not need an entire scalar index to
pass its worst-case test. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail ShortTail.Greedy ColumnLR Finset
open scoped BigOperators

theorem signed_at_actual_prefix (n:ℕ) (hn:65≤n) (d:ℕ) (μ:YoungDiagram) (V:Tableau n μ)
    (H:(2,0)∈μ) (N:(1,1)∈μ) (jp:2≤chosenDepth (parityIndex n) d)
    (actual:rowPrefix μ.transpose (chosenDepth (parityIndex n) d)≤boundCols (parityIndex n) (armRadius n) d)
    (small:boundCols (parityIndex n) (armRadius n) d<degree (parityIndex n) (armRadius n))
    (ok:numericQ (parityIndex n) (armRadius n) d (μ.colLen (chosenDepth (parityIndex n) d-1))=true):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  let m:=parityIndex n;let r:=armRadius n;let j:=chosenDepth m d;let S:=boundCols m r d
  change 2≤j at jp
  change rowPrefix μ.transpose j≤S at actual
  change S<degree m r at small
  have size:μ.card=n:=by simpa using (Fintype.card_congr V).symm
  have nn:degree m r=n:=(index_decomposition hn).symm
  have target:μ.card=degree m r:=size.trans nn.symm
  obtain ⟨q,u,eq,qp,qr,qu,uBound,rawCap,headFloor,split⟩:=
    actual_prefix_break_at μ jp actual ((by rw [target];exact small):S<μ.card) H N
  have qc:numericQ m r d q=true:=eq ▸ ok
  let a:=borrow m r d q
  obtain ⟨h₁,h₂,mid,equal,length,h1,h2⟩:=split a (by
    obtain h|h:=(scalar_data qc).2.2.2.2
    · exact Or.inl h
    · exact Or.inr h.2)
  let l:=μ.transpose.rowLens;let raw:=l.drop j
  change l.take j=(h₁::h₂::mid)++loanCols a u q at equal
  have full:h₁::h₂::(mid++loanCols a u q++raw)=l:=by simpa only [equal,List.cons_append,List.append_assoc] using List.take_append_drop j l
  have cut:(l.take j).sum≤S:=by dsimp only [l];rwa [Marked.sum_take_rows]
  have jl:j≤l.length:=by by_contra! h;rw [List.take_of_length_le (by omega),YoungDiagram.sum_rowLens_eq_card,YoungDiagram.card_transpose,target] at cut;omega
  have LL:((h₁::h₂::mid)++loanCols a u q).length=j:=equal▸List.length_take_of_le jl
  have ord:raw.Pairwise (·≥·):=μ.transpose.rowLens_sorted.pairwise.sublist (List.drop_sublist j l)
  have out:=adaptive_actual_cuts μ (parityIndex_ge_ten hn) qc jp qp qu h1 h2 mid raw full length LL
    (equal▸headFloor) (equal▸cut) uBound rawCap ord target small
  intro p;exact (out p).2 _ (largeTableau n hn) V
#print axioms signed_at_actual_prefix
end
end KiwiLean.S0047.Adaptive
