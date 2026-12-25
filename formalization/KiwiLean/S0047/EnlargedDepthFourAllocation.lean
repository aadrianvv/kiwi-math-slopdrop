import KiwiLean.S0047.EnlargedDepthFourNumerics
import KiwiLean.S0047.EnlargedAdaptiveClippedArea
import KiwiLean.S0047.EnlargedTwistedIntermediateAllocation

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

lemma depth_four_check_extract {m r f b c q v : ℕ} (C:depthFourCheck m r=true)
    (rows:(f,b,c,q) ∈ depthFourRows m) (vp:0<v) (vq:v≤q):
    max 4 v*(r+4)≤4*(triangle m+r-f-b-c-q-v+r) ∧
    ∀ a k, a≤4 → k≤(Demand.other m).length → depthFourHall m r f b c q v a k=true := by
  have K:=List.all_eq_true.mp C (f,b,c,q) rows
  have B:=List.all_eq_true.mp K (v-1) (List.mem_range.mpr (by omega))
  have he:v-1+1=v:=by omega
  simp only [he,Bool.and_eq_true,decide_eq_true_eq] at B
  refine ⟨B.1,?_⟩
  intro a k ha hk
  exact List.all_eq_true.mp (List.all_eq_true.mp B.2 a (List.mem_range.mpr (by omega))) k (List.mem_range.mpr (by omega))

lemma depth_four_tail_bound (ys:List ℕ) {v H t:ℕ} (vp:0<v) (cap:∀i∈ys,i≤v) (mass:ys.sum=H):
    H/v*min t v+min t (H%v)≤(ys.map (min t)).sum:=by
  by_cases h:t≤v
  · rw [min_eq_left h]
    exact Adaptive.clipped_area_bound ys vp h cap mass.ge
  · have V:v≤t:=by omega
    rw [min_eq_right V,min_eq_right (le_trans (Nat.mod_lt _ vp).le V)]
    have Emap:(ys.map (min t))=ys:=by
      clear mass
      induction ys with
      | nil=>rfl
      | cons x xs ih=>
        rw [List.map_cons,min_eq_right (le_trans (cap x (by simp)) V)]
        congr 1
        exact ih (fun i hi=>cap i (by simp [hi]))
    rw [Emap]
    rw [Nat.mul_comm (H/v) v]
    have E:=Nat.mod_add_div H v
    omega

theorem depth_four_allocation {m r f b c q v:ℕ} (ys:List ℕ)
    (C:depthFourCheck m r=true) (shape:(f,b,c,q)∈depthFourRows m)
    (vp:0<v) (vq:v≤q) (cap:∀i∈ys,i≤v)
    (mass:ys.sum=triangle m+r-f-b-c-q-v)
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
    have K:=(depth_four_check_extract C shape vp vq).2 P.card Q.card (by omega) QB
    unfold depthFourHall at K
    simp only [decide_eq_true_eq] at K
    have H:=depth_four_tail_bound ys vp cap mass (t:=P.card+Q.card)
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

#print axioms depth_four_allocation
end
end KiwiLean.S0047.ShortTail
