import KiwiLean.S0047.EnlargedAdaptiveActualCorner
/-! An actual gap between two successive column heights allows the
no-loan cut to use any separating integer. In particular it need not
price the short-arm rows at the last large column height. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail ShortTail.Greedy ColumnLR Finset
open scoped BigOperators

theorem signed_at_column_gap (n:ℕ) (hn:65≤n) (d q:ℕ) (μ:YoungDiagram) (V:Tableau n μ)
    (H:(2,0)∈μ) (N:(1,1)∈μ) (jp:2≤chosenDepth (parityIndex n) d)
    (actual:rowPrefix μ.transpose (chosenDepth (parityIndex n) d)≤boundCols (parityIndex n) (armRadius n) d)
    (small:boundCols (parityIndex n) (armRadius n) d<degree (parityIndex n) (armRadius n))
    (qp:0<q) (lower:q≤μ.colLen (chosenDepth (parityIndex n) d-1))
    (upper:∀x∈μ.transpose.rowLens.drop (chosenDepth (parityIndex n) d),x≤q)
    (zero:borrow (parityIndex n) (armRadius n) d q=0)
    (ok:numericQ (parityIndex n) (armRadius n) d q=true):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  let m:=parityIndex n;let r:=armRadius n;let j:=chosenDepth m d;let S:=boundCols m r d
  change 2≤j at jp
  change rowPrefix μ.transpose j≤S at actual
  change S<degree m r at small
  change borrow m r d q=0 at zero
  have size:μ.card=n:=by simpa using (Fintype.card_congr V).symm
  have nn:degree m r=n:=(index_decomposition hn).symm
  have target:μ.card=degree m r:=size.trans nn.symm
  obtain ⟨v,u,id,_,vr,_,_,_,headFloor,split⟩:=
    actual_prefix_break_at μ jp actual ((by rw [target];exact small):S<μ.card) H N
  have qv:q≤v:=by rwa [id]
  obtain ⟨h₁,h₂,mid,equal,length,h1,h2⟩:=split 0 (Or.inl rfl)
  let l:=μ.transpose.rowLens;let raw:=l.drop j
  have E:l.take j=(h₁::h₂::mid)++loanCols (borrow m r d q) q q:=by
    simpa only [zero,loanCols,ite_true] using equal
  have full:h₁::h₂::(mid++loanCols (borrow m r d q) q q++raw)=l:=by
    simpa only [E,List.cons_append,List.append_assoc] using List.take_append_drop j l
  have cut:(l.take j).sum≤S:=by dsimp only [l];rwa [Marked.sum_take_rows]
  have jl:j≤l.length:=by by_contra! h;rw [List.take_of_length_le (by omega),YoungDiagram.sum_rowLens_eq_card,YoungDiagram.card_transpose,target] at cut;omega
  have LL:((h₁::h₂::mid)++loanCols (borrow m r d q) q q).length=j:=E▸List.length_take_of_le jl
  have ord:raw.Pairwise (·≥·):=μ.transpose.rowLens_sorted.pairwise.sublist (List.drop_sublist j l)
  have length':mid.length=j-2-(if borrow m r d q=0 then 0 else 2):=by simpa only [zero] using length
  have floor:∀x∈l.take j,q≤x:=fun x hx=>qv.trans (headFloor x hx)
  have jbound:j*q≤S:=(Nat.mul_le_mul_left j qv).trans vr
  have e:j-1+1=j:=by omega
  have qq:q+(j-1)*q≤S:=by rw [←e,Nat.add_one_mul] at jbound;omega
  have out:=adaptive_actual_cuts μ (parityIndex_ge_ten hn) ok jp qp le_rfl h1 h2 mid raw full length' LL
    (E▸floor) (E▸cut) qq upper ord target small
  intro p;exact (out p).2 _ (largeTableau n hn) V
#print axioms signed_at_column_gap
end
end KiwiLean.S0047.Adaptive
