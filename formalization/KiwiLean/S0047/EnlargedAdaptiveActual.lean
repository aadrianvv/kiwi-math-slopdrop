import KiwiLean.S0047.EnlargedAdaptivePrefixBreak
import KiwiLean.S0047.EnlargedAdaptiveRealize
import KiwiLean.S0047.EnlargedAdaptiveExclusion
import KiwiLean.S0047.EnlargedZeroActual
/-! Close all high four-row-sum nonhooks at any checked intermediate
parity index, for every degree and every radius of that index. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail ShortTail.Greedy ColumnLR Finset
open scoped BigOperators

lemma radius_window {n:ℕ} (hn:65≤n):armRadius n≤radiusAll (parityIndex n):=by
  let m:=parityIndex n;let r:=armRadius n
  have B:=index_radius_window hn
  change (m%2=1→2*r<m+1)∧(m%2=0→2*r<3*m+6) at B
  change r≤(if m%2=1 then (m-1)/2 else 3*m/2+2)
  split <;>omega

theorem signed_high_nonhook_of_checked_index (n:ℕ) (hn:65≤n) (g:numericM (parityIndex n)=true)
    (μ:YoungDiagram) (V:Tableau n μ) (H:(2,0)∈μ) (N:(1,1)∈μ)
    (W:2*parityIndex n+4≤rowPrefix μ 4):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  let m:=parityIndex n;let r:=armRadius n
  by_cases zero:r=0
  · have h:2<μ.colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp H
    have w:1<μ.rowLen 1:=YoungDiagram.mem_iff_lt_rowLen.mp N
    have w':=μ.rowLen_anti 0 1 (by decide)
    have need:ExteriorRequired μ:=by unfold ExteriorRequired;omega
    obtain ⟨A,B⟩:=(large_zero_actual n hn zero).double_required μ V need
    rintro (_|_) <;>assumption
  obtain P|⟨d,dp,du,_,actual,prev⟩:=Marked.adaptive_high_restriction n hn μ V H N W
  · exact P
  let j:=chosenDepth m d;let S:=boundCols m r d
  change rowPrefix μ.transpose j≤S at actual
  have G:=index_geometry_checked g (by omega:0<r) (radius_window hn) dp du
  have base:3≤j ∧ S<degree m r:=of_decide_eq_true (Bool.and_eq_true_iff.mp G).1
  have size:μ.card=n:=by simpa using (Fintype.card_congr V).symm
  have nn:degree m r=n:=(index_decomposition hn).symm
  have target:μ.card=degree m r:=size.trans nn.symm
  change d=1 ∨ rowPrefix μ (d-1)≤2*m+3 ∧ (n≤2*m+3+S ∨ (d-1)*j*n≤(2*m+3)*S) at prev
  have rem:¬(1<d ∧ boundCols m r d+2*m+3<degree m r ∧
       (2*m+3)*boundCols m r d<(d-1)*chosenDepth m d*degree m r):=by
    change ¬(1<d ∧ S+2*m+3<degree m r ∧ (2*m+3)*S<(d-1)*j*degree m r)
    rw [nn];omega
  obtain ⟨q,u,qp,qr,qu,uBound,rawCap,headFloor,split⟩:=
    actual_prefix_break μ (by omega:2≤j) actual ((by rw [target];exact base.2):S<μ.card) H N
  have Q:q≤S/j:=(Nat.le_div_iff_mul_le (by omega:0<j)).mpr (by simpa only [Nat.mul_comm q j] using qr)
  have qc: numericQ m r d q=true:=(q_geometry_checked G rem qp Q).2.2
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
  have out:=adaptive_actual_cuts μ (parityIndex_ge_ten hn) qc (by omega:2≤j) qp qu h1 h2 mid raw full length LL
    (equal▸headFloor) (equal▸cut) uBound rawCap ord target base.2
  intro p;exact (out p).2 _ (largeTableau n hn) V
#print axioms signed_high_nonhook_of_checked_index
end
end KiwiLean.S0047.Adaptive
