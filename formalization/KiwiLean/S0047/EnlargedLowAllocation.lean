import KiwiLean.S0047.EnlargedHallAllCuts
import KiwiLean.S0047.NarrowGatedColumns
import Mathlib.Data.Fintype.BigOperators

/-! Lift the staircase's numeric cut estimates to actual simultaneous
allocations. The top colours never touch the designated parity column;
there is no remaining Hall test or unspecified integral-flow supplier. -/
namespace KiwiLean.S0047.ShortTail
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators

private lemma list_weight (ys:List ℕ) (f:ℕ→ℕ) :
    (∑i:Fin ys.length,f (ys.get i))=(ys.map f).sum:=by
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map ys f)

private lemma demand_bounds {N m:ℕ} (a:Fin N→ℕ) (lo:∀i,2≤a i) (hi:∀i,a i≤m-2)
    (P:Finset (Fin N)) :
    (∑i∈P,a i)≤(m-2)*P.card ∧
    (∑i∈P,a i)+2*(N-P.card)≤∑i,a i:=by
  have H:(∑i∈P,a i)≤(m-2)*P.card:=calc
    _ ≤ ∑ _i∈P,(m-2) := Finset.sum_le_sum (fun i _=>hi i)
    _ = _ := by simp [Nat.mul_comm]
  have L:2*(N-P.card)≤∑i∈Pᶜ,a i:=calc
    _ = ∑ _i∈Pᶜ,(2:ℕ) := by simp [Finset.card_compl,Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun i _=>lo i)
  exact ⟨H,(Nat.add_le_add_left L _).trans_eq (P.sum_add_sum_compl a)⟩

private def pickCap (w:List ℕ) (c:ℕ) (j:Option (Fin w.length)) : ℕ:=j.elim c w.get
private def pickGate {T:Type} (A:ℕ) (j:Option T) : ℕ:=j.elim 0 (fun _=>A)

/-- `none` is the uniquely forbidden column. Its permitted bottom colours
must still meet its full capacity. All other columns get two disjoint
groups of distinct colours, of exactly their respective prescribed loads. -/
theorem low_allocation {m r q x y z u c A B:ℕ} (ys:List ℕ) (a:Fin A→ℕ) (b:Fin B→ℕ)
    (hm:22≤m) (hr:0<r) (hq:2*q≤m+1) (slots:2*m≤A+B+8) (A4:A≤4)
    (first:q-7≤x) (qy:q≤y) (qz:q≤z) (uEq:u=q) (cq:c≤q) (ysq:∀j∈ys,j≤q)
    (top:x+y+z+q≤2*m-3) (xD:x≤A+B) (yD:y≤A+B) (zD:z≤A+B)
    (area:(staircase m).card+r≤(c::ys).sum+2*m+4)
    (al:∀i,2≤a i) (ah:∀i,a i≤m-2) (bl:∀i,2≤b i) (bh:∀i,b i≤m-2)
    (total:(∑i,a i)+(∑i,b i)=x+y+z+u+c+ys.sum) :
    let w:=x::y::z::u::ys
    ∃U:Option (Fin w.length)→Finset (Fin A),∃V:Option (Fin w.length)→Finset (Fin B),
      (∀i,(univ.filter (fun j=>i∈U j)).card=a i) ∧ (∀i,(univ.filter (fun j=>i∈V j)).card=b i) ∧
      U none=∅ ∧ (∀j,(U j).card+(V j).card=j.elim c w.get):=by
  classical
  let w:=x::y::z::u::ys
  have balance:(∑i,a i)+(∑i,b i)=∑j:Option (Fin w.length),pickCap w c j:=by
    rw [Fintype.sum_option]
    change _=c+∑i:Fin w.length,id (w.get i)
    rw [list_weight]
    simp only [List.map_id,w,List.sum_cons];omega
  have rank (P:Finset (Fin A)) (Q:Finset (Fin B)):
      (∑i∈P,a i)+(∑i∈Q,b i)≤∑j:Option (Fin w.length),min (pickCap w c j) (min (pickGate A j) P.card+Q.card):=by
    have PA:P.card≤A:=by simpa using P.card_le_univ
    have QB:Q.card≤B:=by simpa using Q.card_le_univ
    obtain ⟨maxA,restA⟩:=demand_bounds a al ah P
    obtain ⟨maxB,restB⟩:=demand_bounds b bl bh Q
    have remain:A+B-(P.card+Q.card)=A-P.card+(B-Q.card):=by omega
    have K:=low_forbidden_cut (D:=A+B) (t:=P.card+Q.card) (a:=P.card)
        (demand:=(∑i∈P,a i)+(∑i∈Q,b i)) ys hm hr hq slots (by omega) (by omega)
        first qy qz uEq cq ysq top xD yD zD area
        (by rw [Nat.mul_add];omega) (by rw [remain,Nat.mul_add];omega)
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

#print axioms low_allocation
end
end KiwiLean.S0047.ShortTail
