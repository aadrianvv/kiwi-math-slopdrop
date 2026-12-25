import KiwiLean.S0047.EnlargedAdaptivePhysical
import KiwiLean.S0047.EnlargedAdaptiveExactCorner
import KiwiLean.S0047.EnlargedAdaptiveChoice
/-! If the first two columns are tall enough to retain d cells after
the forced nonhook reserve, the true crossing threshold is exactly K
instead of K+5. This allows a second, independent adaptive cut. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare ColumnLR Representation Shape ShortTail ShortTail.Greedy
theorem adaptive_signed_or_short_prefix_tall (n:ℕ) (hn:65≤n) (d q:ℕ)
    (dl:1≤d) (du:d≤4) (qmax:q≤8) (clear:d*q+7+d≤2*parityIndex n-1)
    (μ:YoungDiagram) (V:Tableau n μ) (H:(2,0)∈μ) (N:(1,1)∈μ)
    (first:d+3≤μ.colLen 0) (second:d+2≤μ.colLen 1) (W:2*parityIndex n-1≤rowPrefix μ d):
    (∀p,0<signedMultiplicity (largeTableau n hn) V p) ∨ (μ.transpose.rowLens.take q).sum≤2*armRadius n+3+q*(d+1):=by
  have P:3≤μ.colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp H
  have Q:2≤μ.colLen 1:=YoungDiagram.mem_iff_lt_colLen.mp N
  have row:1<μ.rowLen 1:=YoungDiagram.mem_iff_lt_rowLen.mp N
  have width:=row.trans_le (μ.rowLen_anti 0 1 (by decide))
  obtain ⟨k,E⟩:=Nat.exists_eq_add_of_le width
  let l:=(List.range k).map fun i=>μ.colLen (2+i)
  have C:μ.transpose.rowLens=μ.colLen 0::μ.colLen 1::l:=by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map];rfl
  let x:=μ.colLen 0-3;let y:=μ.colLen 1-2
  have eq:μ.transpose.rowLens=(x+3)::(y+2)::l:=by simpa only [x,y,Nat.sub_add_cancel P,Nat.sub_add_cancel Q] using C
  have orig:μ=columnShape ((x+3)::(y+2)::l):=by rw [←eq,Shape.original_columns]
  obtain good|bad:=marked_capacity_alternative x y l (armRadius n) d q
  · have K:2*parityIndex n-1≤rowPrefix (columnShape (x::y::l)) d:=by
      have T:=reserve_zero_loss (by dsimp only [x];omega:d≤x) (by dsimp only [y];omega:d≤y) l; rw [←orig] at T; rwa [←T]
    let m:=parityIndex n;let r:=armRadius n
    have hm:=parityIndex_ge_ten hn
    have E:candidate m (r/2) (r%2)=largeDiagram n hn:=by
      rw [candidate_eq_enlarged _ _ _ (by omega)]
      unfold largeDiagram
      congr 1 ;omega
    let a:Tableau n (candidate m (r/2) (r%2)):=E.symm ▸ largeTableau n hn
    have s:=adaptive_marked_band hm (by omega:r%2≤1) (by omega:r=2*(r/2)+r%2)
      dl du qmax clear a x y l μ orig V K good
    left;intro p;rw [←signedMultiplicity_shape E rfl a (largeTableau n hn) V V p];exact s p
  · right;simpa only [eq] using bad

theorem crossing_at {μ:YoungDiagram} {k:ℕ} (W:k≤rowPrefix μ 4):
    ∃ d:ℕ,0<d ∧ d≤4 ∧ k≤rowPrefix μ d ∧
        (d=1 ∨ rowPrefix μ (d-1)≤k-1):=by
  by_cases a:k≤rowPrefix μ 1
  · exact ⟨1,by decide,by decide,a,Or.inl rfl⟩
  by_cases b:k≤rowPrefix μ 2
  · exact ⟨2,by decide,by decide,b,Or.inr (by change rowPrefix μ 1≤_;omega)⟩
  by_cases c:k≤rowPrefix μ 3
  · exact ⟨3,by decide,by decide,c,Or.inr (by change rowPrefix μ 2≤_;omega)⟩
  exact ⟨4,by decide,by decide,W,Or.inr (by change rowPrefix μ 3≤_;omega)⟩

#print axioms adaptive_signed_or_short_prefix_tall
#print axioms crossing_at
end
end KiwiLean.S0047.Marked
