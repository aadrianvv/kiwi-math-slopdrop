import KiwiLean.S0047.EnlargedAdaptive76Corner
import KiwiLean.S0047.EnlargedAdaptive76Room
import KiwiLean.S0047.EnlargedAdaptiveTallReserve
/-! Close all literal degree-76 outputs in the last numerical corner:
a fourth tall column supplies the marked band, and otherwise the
special five-cell short allocation gives the signed packet directly. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.UniversalTensorSquare OAI.Saxl OAI.Saxl.Columns Marked ColumnLR Shape

theorem corner76_physical (n:ℕ) (hn:65≤n) (hm:parityIndex n=11) (hr:armRadius n=5)
    (μ:YoungDiagram) (V:Tableau n μ) (cross:21≤rowPrefix μ 3)
    (head:rowPrefix μ.transpose 3≤25) (Q:μ.colLen 2=8):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  let a:=μ.colLen 0;let b:=μ.colLen 1;let c:=μ.colLen 2
  have C:8≤c:=Q.ge
  have B:8≤b:=C.trans (μ.colLen_anti 1 2 (by decide))
  have A:8≤a:=B.trans (μ.colLen_anti 0 1 (by decide))
  have row:2<μ.rowLen 0:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega:0<μ.colLen 2))
  obtain ⟨k,E⟩:=Nat.exists_eq_add_of_le row
  let l:=(List.range k).map fun i=>μ.colLen (3+i)
  have orig:a::b::c::l=μ.transpose.rowLens:=by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map];rfl
  have size:μ.card=76:=by
    have D:=index_decomposition hn;rw [hm,hr] at D;norm_num [triangle] at D
    have sz:μ.card=n:=by simpa using (Fintype.card_congr V).symm
    omega
  have cap:a+b+c≤25:=by rw [←sum_take_rows,←orig] at head;simp only [List.take_succ_cons,List.take_zero,List.sum_cons,List.sum_nil,Nat.add_zero] at head;omega
  have eq:candidate 11 2 1=largeDiagram n hn:=by
    rw [candidate_eq_enlarged _ _ _ (by decide)]
    unfold largeDiagram;congr 1 <;>omega
  let T:Tableau n (candidate 11 2 1):=eq.symm ▸ largeTableau n hn
  by_cases small:∀v∈l,v≤7
  · have ord:(a::b::c::l).Pairwise (·≥·):=orig ▸ μ.transpose.rowLens_sorted.pairwise
    have G:=corner76_actual μ l orig A B C cap small ord.of_cons.of_cons.of_cons size
    have E₀:enlarged 11 (5/2) (1+5%2) (by decide) (by decide)=largeDiagram n hn:=by
      unfold largeDiagram;congr 1 <;>omega
    rw [E₀] at G
    exact fun p=>(G p).2 _ (largeTableau n hn) V
  push Not at small
  obtain ⟨v,hv,large⟩:=small
  cases e:l with
  | nil=>simp [e] at hv
  | cons z t=>
    have sorted:(a::b::c::z::t).Pairwise (·≥·):=by rw [←e,orig];exact μ.transpose.rowLens_sorted.pairwise
    have Z:8≤z:=by
      rw [e] at hv
      rcases List.mem_cons.mp hv with zz|tail
      · omega
      · exact large.trans_le ((List.pairwise_cons.mp sorted.of_cons.of_cons.of_cons).1 _ tail)
    let x:=a-3;let y:=b-2
    have prec:μ=columnShape ((x+3)::(y+2)::c::z::t):=by
      rw [show x+3=a by dsimp only [x];omega,show y+2=b by dsimp only [y];omega,←e,orig,original_columns]
    have K:21≤rowPrefix (columnShape (x::y::c::z::t)) 3:=by
      have P:=reserve_zero_loss (by dsimp only [x];omega:3≤x) (by dsimp only [y];omega:3≤y) (c::z::t)
      rw [←prec] at P;rwa [←P]
    have O:=adaptive_marked_band (M:=11) (by decide:10≤11) (by decide:1≤1) (by decide:5=2*2+1)
      (by decide:1≤3) (by decide:3≤4) (by decide:3≤8) (by decide) T x y (c::z::t) μ prec V K
      (fourth_room t B C Z)
    intro p;rw [←signedMultiplicity_shape eq rfl T (largeTableau n hn) V V p];exact O p

#print axioms corner76_physical
end
end KiwiLean.S0047.Adaptive
