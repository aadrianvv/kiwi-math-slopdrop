import KiwiLean.S0047.EnlargedTwistedIntermediateCut
import KiwiLean.S0047.NarrowGatedColumns
namespace KiwiLean.S0047.ShortTail
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators
private lemma list_weight (ys:List ℕ) (f:ℕ→ℕ) :
    (∑i:Fin ys.length,f (ys.get i))=(ys.map f).sum:=by
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map ys f)

private def pickCap (w:List ℕ) (c:ℕ) (j:Option (Fin w.length)) : ℕ:=j.elim c w.get
private def pickGate {T:Type} (A:ℕ) (j:Option T) : ℕ:=j.elim 0 (fun _=>A)


private lemma demand_lower {N:ℕ} (a:Fin N→ℕ) (lo:∀i,2≤a i) (P:Finset (Fin N)) :
    (∑i∈P,a i)+2*(N-P.card)≤∑i,a i:=by
  have L:2*(N-P.card)≤∑i∈Pᶜ,a i:=calc
    _ = ∑ _i∈Pᶜ,(2:ℕ) := by simp [Finset.card_compl,Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun i _=>lo i)
  exact (Nat.add_le_add_left L _).trans_eq (P.sum_add_sum_compl a)

theorem intermediate_low_allocation {m r q x y z u c:ℕ} (ys:List ℕ)
    (hm:ColumnLR.IntermediateIndex m) (odd:m%2=1→2*r<m+1)
    (even:m%2=0→2*r<3*m+6) (hr:0<r) (hq:q≤(2*m+3)/4)
    (first:q-7≤x) (qy:q≤y) (qz:q≤z) (uEq:u=q) (cq:c≤q) (ysq:∀j∈ys,j≤q)
    (top:x+y+z+q≤2*m-3)
    (area:triangle m+r-2*m-3-r%2≤(c::ys).sum)
    (al:∀i,2≤(Demand.marked m r).get i) (bl:∀i,2≤(Demand.other m).get i)
    (total:(∑i,(Demand.marked m r).get i)+(∑i,(Demand.other m).get i)=x+y+z+u+c+ys.sum)
    (slots:2*m≤(Demand.marked m r).length+(Demand.other m).length+8)
    (sat:q+7≤(Demand.marked m r).length+(Demand.other m).length)
    (xD:x≤(Demand.marked m r).length+(Demand.other m).length)
    (yD:y≤(Demand.marked m r).length+(Demand.other m).length)
    (zD:z≤(Demand.marked m r).length+(Demand.other m).length) :
    let a:=Demand.marked m r; let b:=Demand.other m; let w:=x::y::z::u::ys
    ∃U:Option (Fin w.length)→Finset (Fin a.length),∃V:Option (Fin w.length)→Finset (Fin b.length),
      (∀i,(univ.filter (fun j=>i∈U j)).card=a.get i) ∧ (∀i,(univ.filter (fun j=>i∈V j)).card=b.get i) ∧
      U none=∅ ∧ (∀j,(U j).card+(V j).card=j.elim c w.get):=by
  classical
  let A:=(Demand.marked m r).length
  let B:=(Demand.other m).length
  let a:Fin A→ℕ:=(Demand.marked m r).get
  let b:Fin B→ℕ:=(Demand.other m).get
  let w:=x::y::z::u::ys
  change (∑i,a i)+(∑i,b i)=x+y+z+u+c+ys.sum at total
  change 2*m≤A+B+8 at slots
  change q+7≤A+B at sat
  change x≤A+B at xD
  change y≤A+B at yD
  change z≤A+B at zD
  have balance:(∑i,a i)+(∑i,b i)=∑j:Option (Fin w.length),pickCap w c j:=by
    rw [Fintype.sum_option]
    change _=c+∑i:Fin w.length,id (w.get i)
    rw [list_weight]
    simp only [List.map_id,w,List.sum_cons];omega
  have rank (P:Finset (Fin A)) (Q:Finset (Fin B)):
      (∑i∈P,a i)+(∑i∈Q,b i)≤∑j:Option (Fin w.length),min (pickCap w c j) (min (pickGate A j) P.card+Q.card):=by
    have PA:P.card≤A:=by simpa using P.card_le_univ
    have QB:Q.card≤B:=by simpa using Q.card_le_univ
    have restA:=demand_lower a al P
    have restB:=demand_lower b bl Q
    have maxA:=subset_exact_cut_bound (Demand.marked m r) P
    have maxB:=subset_exact_cut_bound (Demand.other m) Q
    have A4:A=4:=rfl
    have remain:A+B-(P.card+Q.card)=A-P.card+(B-Q.card):=by omega
    have zer:(P.card+Q.card=0)→(∑i∈P,a i)+(∑i∈Q,b i)=0:=by
      intro Z
      have p0:P=∅:=Finset.card_eq_zero.mp (by omega)
      have q0:Q=∅:=Finset.card_eq_zero.mp (by omega)
      simp [p0,q0]
    have K:=intermediate_forbidden_cut (D:=A+B) (t:=P.card+Q.card) (a:=P.card)
        (demand:=(∑i∈P,a i)+(∑i∈Q,b i)) ys hm odd even hr hq slots sat (by omega) (by omega)
        (by omega) (by change P.card+Q.card-P.card≤B;omega)
        first qy qz uEq cq ysq top xD yD zD area
        (by rw [Nat.add_sub_cancel_left];exact Nat.add_le_add maxA maxB)
        zer (by rw [remain,Nat.mul_add];omega)
    rw [Fintype.sum_option]
    change _ ≤ min c (min 0 P.card+Q.card)+∑i:Fin w.length,min (w.get i) (min A P.card+Q.card)
    rw [Nat.min_eq_right PA,list_weight w (fun v=>min v (P.card+Q.card))]
    simp only [Nat.zero_min,Nat.zero_add,w,List.map_cons,List.sum_cons] 
    have e:(fun v=>min v (P.card+Q.card))=min (P.card+Q.card):=funext (fun v=>Nat.min_comm _ _)
    rw [e]
    have e':P.card+Q.card-P.card=Q.card:=Nat.add_sub_cancel_left _ _
    rw [e'] at K
    simpa only [Nat.min_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using K
  obtain ⟨U,V,rows,cols,bound,load⟩:=NarrowGate.fill_gates a b (pickCap w c) (pickGate A) balance rank
  exact ⟨U,V,rows,cols,Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (bound none)),load⟩

#print axioms intermediate_low_allocation
end
end KiwiLean.S0047.ShortTail
