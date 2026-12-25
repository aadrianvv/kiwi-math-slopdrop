import KiwiLean.S0047.EnlargedTwistedIntermediateSlimActual
import KiwiLean.S0047.EnlargedLiteralTails
namespace KiwiLean.S0047.ShortTail
open OAI.Saxl

set_option maxHeartbeats 0 in
theorem intermediate_short_budget {m r:ℕ} (hm:ColumnLR.IntermediateIndex m)
    (odd:m%2=1→2*r<m+1) (even:m%2=0→2*r<3*m+6) :
    let p:=(2*m+3)/4
    p*(r+4)≤4*((staircase m).card+2*r-(2*m+3+2*p)):=by
  unfold ColumnLR.IntermediateIndex at hm
  rcases hm with h|h|h|h|h|h|h|h <;> subst m <;>
    dsimp <;> rw [staircase_card] <;> norm_num at odd even ⊢ <;> omega

def MidIndex (m:ℕ) : Prop := 10≤m ∧ m≤21

lemma intermediate_is_mid {m:ℕ} (hm:ColumnLR.IntermediateIndex m) : MidIndex m := by
  unfold ColumnLR.IntermediateIndex at hm
  constructor <;> omega

set_option maxHeartbeats 0 in
theorem midrange_short_budget {m r:ℕ} (hm:MidIndex m)
    (odd:m%2=1→2*r<m+1) (even:m%2=0→2*r<3*m+6) :
    let p:=(2*m+3)/4
    p*(r+4)≤4*((staircase m).card+2*r-(2*m+3+2*p)):=by
  obtain ⟨lo,hi⟩:=hm
  interval_cases m <;>
    dsimp <;> rw [staircase_card] <;> norm_num at odd even ⊢ <;> omega

private lemma below_prefix (l:List ℕ) (k:ℕ) (ord:l.Pairwise (·≥·)) {i:ℕ} (h:i∈l.drop k) :
    k*i≤(l.take k).sum:=by
  induction k generalizing l with
  | zero=>simp
  | succ k ih=>
    cases l with
    | nil=>simp at h
    | cons x l=>
      change i∈l.drop k at h
      have xi:= (List.pairwise_cons.mp ord).1 i (List.mem_of_mem_drop h)
      have tailBound:=ih l (List.pairwise_cons.mp ord).2 h
      simp only [List.take_succ_cons,List.sum_cons,Nat.succ_mul];omega

private lemma skip_sub (l:List ℕ) (j:Option ℕ) : (skipColumn l j).Sublist l :=by
  cases j with
  | none=>exact .refl l
  | some i=>exact List.eraseIdx_sublist l i

private lemma skip_cost (l:List ℕ) (j:Option ℕ) {p:ℕ} (h:∀x∈l,x≤p) :
    l.sum≤(skipColumn l j).sum+p:=by
  cases j with
  | none=>change l.sum≤l.sum+p;omega
  | some i=>
    change l.sum≤(l.eraseIdx i).sum+p
    induction l generalizing i with
    | nil=>simp
    | cons x l ih=>
      cases i with
      | zero=>change x+l.sum≤l.sum+p;have:=h x (by simp);omega
      | succ i=>
        have H:=ih (fun v hv=>h v (List.mem_cons_of_mem _ hv)) i
        change x+l.sum≤x+(l.eraseIdx i).sum+p;omega

private lemma area_split (l:List ℕ) (k:ℕ) : (l.take k).sum+(l.drop k).sum=l.sum:=by
  rw [←List.sum_append,List.take_append_drop]

theorem literal_midrange_short {m r:ℕ} (μ:YoungDiagram) (hm:MidIndex m) (odd:m%2=1→2*r<m+1) (even:m%2=0→2*r<3*m+6)
    (area:μ.card=(staircase m).card+2*r) (low:(μ.rowLens.take 4).sum≤2*m+3)
    (first second:Option ℕ) :
    let tail:=skipColumn (skipColumn (μ.rowLens.drop 4) first) second
    ∃ ys:List ℕ,Fits ys (tail.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
        (r%2=1 ∨ ∀j,0<j→ys.count j%2=0):=by
  let p:=(2*m+3)/4
  let L:=μ.rowLens.drop 4
  let G:=skipColumn L first
  let H:=skipColumn G second
  have cap:∀i∈L,i≤p:=by
    intro i hi;have X:=below_prefix μ.rowLens 4 μ.rowLens_sorted.pairwise hi;dsimp [p];omega
  have sub:G.Sublist L:=skip_sub _ _
  have sub':H.Sublist G:=skip_sub _ _
  have capG:∀i∈G,i≤p:=fun i h=>cap i (sub.subset h)
  have cost:=skip_cost L first cap
  have cost':G.sum≤H.sum+p:=skip_cost G second capG
  have tot:=area_split μ.rowLens 4;rw [μ.sum_rowLens_eq_card] at tot
  change _+L.sum=μ.card at tot
  change L.sum≤G.sum+p at cost
  have hm10 : 10≤m := hm.1
  have P4:4≤p:=by dsimp [p]; omega
  have ord:=μ.rowLens_sorted.pairwise.sublist ((sub'.trans sub).trans (List.drop_sublist ..))
  have capH:∀i∈H,i≤p:=fun i h=>capG i (sub'.subset h)
  have clip:=clip_budget H P4 capH
  have req:=midrange_short_budget hm odd even
  have room:p*(r+4)≤4*H.sum:=by
    change p*(r+4)≤4*((staircase m).card+2*r-(2*m+3+2*p)) at req
    omega
  have room':r+4≤(H.map (min 4)).sum:=Nat.le_of_mul_le_mul_left (le_trans room clip) (by omega)
  change r+4≤(List.map (min 4) (skipColumn (skipColumn (μ.rowLens.drop 4) first) second)).sum at room'
  apply admissible_load
  · exact ord.map (min 4) (fun _ _ h=>by omega)
  · intro j hj;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hj;apply min_le_left
  · split <;>omega

theorem literal_intermediate_short {m r:ℕ} (μ:YoungDiagram) (hm:ColumnLR.IntermediateIndex m) (odd:m%2=1→2*r<m+1) (even:m%2=0→2*r<3*m+6)
    (area:μ.card=(staircase m).card+2*r) (low:(μ.rowLens.take 4).sum≤2*m+3)
    (first second:Option ℕ) :
    let tail:=skipColumn (skipColumn (μ.rowLens.drop 4) first) second
    ∃ ys:List ℕ,Fits ys (tail.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
        (r%2=1 ∨ ∀j,0<j→ys.count j%2=0):=by
  exact literal_midrange_short μ (intermediate_is_mid hm) odd even area low first second

#print axioms literal_midrange_short
#print axioms literal_intermediate_short
end KiwiLean.S0047.ShortTail
