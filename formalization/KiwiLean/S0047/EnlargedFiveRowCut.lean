import KiwiLean.S0047.EnlargedDepthFourAllocation
/-! The exact typed Hall test for a supplied short load, without a depth-four row-sum template or any bound uniform in the tail. -/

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

def fiveRowCut (m r f b c q v:ℕ) (ys:List ℕ) (a k:ℕ):Prop :=
  let t:=a+k
  exactCutBound (Demand.marked m r) a + exactCutBound (Demand.other m) k ≤
      min t (f-6)+min t b+min t c+min t q+min k (v-r%2)+(ys.map (min t)).sum

theorem five_row_allocation {m r f b c q v:ℕ} (ys:List ℕ)
    (check:∀a k,a≤4→k≤(Demand.other m).length→fiveRowCut m r f b c q v ys a k)
    (total:(∑i,(Demand.marked m r).get i)+(∑i,(Demand.other m).get i)=(f-6)+b+c+q+(v-r%2)+ys.sum):
    let a:=Demand.marked m r; let bD:=Demand.other m; let w:=(f-6)::b::c::q::ys
    ∃U:Option (Fin w.length)→Finset (Fin a.length),∃V:Option (Fin w.length)→Finset (Fin bD.length),
      (∀i,(univ.filter (fun j=>i∈U j)).card=a.get i) ∧ (∀i,(univ.filter (fun j=>i∈V j)).card=bD.get i) ∧
      U none=∅ ∧ (∀j,(U j).card+(V j).card=j.elim (v-r%2) w.get):=by
  classical
  let A:=(Demand.marked m r).length
  let B:=(Demand.other m).length
  let a:Fin A→ℕ:=(Demand.marked m r).get
  let d:Fin B→ℕ:=(Demand.other m).get
  let w:=(f-6)::b::c::q::ys
  let v':=v-r%2
  change (∑i,a i)+(∑i,d i)=(f-6)+b+c+q+v'+ys.sum at total
  have balance:(∑i,a i)+(∑i,d i)=∑j:Option (Fin w.length),pickCap w v' j:=by
    rw [Fintype.sum_option]
    change _=v'+∑i:Fin w.length,id (w.get i)
    rw [list_weight]
    simp only [List.map_id,w,List.sum_cons];omega
  have rank (P:Finset (Fin A)) (Q:Finset (Fin B)):
      (∑i∈P,a i)+(∑i∈Q,d i)≤∑j:Option (Fin w.length),min (pickCap w v' j) (min (pickGate A j) P.card+Q.card):=by
    have PA:P.card≤A:=by simpa using P.card_le_univ
    have QB:Q.card≤B:=by simpa using Q.card_le_univ
    have maxA:=subset_exact_cut_bound (Demand.marked m r) P
    have maxB:=subset_exact_cut_bound (Demand.other m) Q
    have A4:A=4:=rfl
    have K:=check P.card Q.card (by omega) QB
    unfold fiveRowCut at K
    rw [Fintype.sum_option]
    change _ ≤ min v' (min 0 P.card+Q.card)+∑i:Fin w.length,min (w.get i) (min A P.card+Q.card)
    rw [Nat.min_eq_right PA,list_weight w (fun x=>min x (P.card+Q.card))]
    simp only [Nat.zero_min,Nat.zero_add,w,List.map_cons,List.sum_cons]
    have e:(fun x=>min x (P.card+Q.card))=min (P.card+Q.card):=funext (fun x=>Nat.min_comm _ _)
    rw [e]
    rw [min_comm v' Q.card]
    apply le_trans (Nat.add_le_add maxA maxB)
    simp only [min_comm (f-6), min_comm b, min_comm c, min_comm q]
    dsimp only [v'] at *
    omega
  obtain ⟨U,V,rows,cols,bound,load⟩:=NarrowGate.fill_gates a d (pickCap w v') (pickGate A) balance rank
  exact ⟨U,V,rows,cols,Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (bound none)),load⟩

#print axioms five_row_allocation
end
end KiwiLean.S0047.ShortTail
