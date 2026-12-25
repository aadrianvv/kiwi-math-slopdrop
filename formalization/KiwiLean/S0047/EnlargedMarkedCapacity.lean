import KiwiLean.S0047.EnlargedMarkedReserve
import KiwiLean.S0047.EnlargedHighAlternative
import KiwiLean.S0047.EnlargedBandSrcCapacityCapacity

/-! The two physical reservations reduce the first four rows by at most five,
and sorting the reduced columns can only increase the true eight-column band
capacity. Thus the already-proved dense branch and the marked branch exhaust
the high-four-row regime, not just two unrelated sufficient tests. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare ShortTail.Greedy Finset
open scoped BigOperators

lemma min_sum_next (v:List ℕ) (d:ℕ):
    (v.map (min (d+1))).sum=(v.map (min d)).sum+v.countP (fun n=>decide (d<n)):=by
  induction v with
  | nil=>simp
  | cons a t ih=>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,decide_eq_true_eq,ih]
    simp only [Nat.min_def];split_ifs <;>omega

lemma rowsum_columns (v:List ℕ) (d:ℕ):rowPrefix (columnShape v) d=(v.map (min d)).sum:=by
  induction d with
  | zero=>
    change 0=_
    induction v with
    | nil=>rfl
    | cons a t I=>simpa only [List.map_cons,List.sum_cons,Nat.zero_min,Nat.zero_add] using I
  | succ d ih=>rw [rowPrefix_succ,ih,columnShape_rowLen,min_sum_next]

lemma reserve_four (x y:ℕ) (v:List ℕ):
    rowPrefix (columnShape ((x+3)::(y+2)::v)) 4≤rowPrefix (columnShape (x::y::v)) 4+5:=by
  simp only [rowsum_columns,List.map_cons,List.sum_cons,Nat.min_def];split_ifs <;>omega

lemma sub_sum {u v:List ℕ} (H:u.Sublist v):u.sum≤v.sum:=by
  induction H with
  | slnil=>rfl
  | cons a _ I=>simp only [List.sum_cons];omega
  | cons_cons a _ I=>simp only [List.sum_cons];omega

lemma before_largest (x:ℕ) (v:List ℕ) (h:(x::v).Pairwise (·≥·)) (k:ℕ):
    (v.take k).sum≤((x::v).take k).sum:=by
  induction k generalizing x v with
  | zero=>simp
  | succ k ih=>
    cases v with
    | nil=>simp
    | cons y ys=>
      have xy:= (List.pairwise_cons.mp h).1 y (by simp)
      have I:=ih y ys (List.pairwise_cons.mp h).2
      simp only [List.take_succ_cons,List.sum_cons]
      omega

lemma sorted_subsum {u v:List ℕ} (H:u.Sublist v) (sort:v.Pairwise (·≥·)):u.sum≤(v.take u.length).sum:=by
  induction H with
  | slnil=>simp
  | @cons a u v h ih=>
    exact (ih (List.pairwise_cons.mp sort).2).trans (before_largest _ _ sort _)
  | @cons_cons a u v h ih=>
    have H:=ih (List.pairwise_cons.mp sort).2
    simpa only [List.length_cons,List.take_succ_cons,List.sum_cons, Nat.add_le_add_iff_left] using H

lemma drop_nonpos (v:List ℕ):((v.filter (fun a=>0<a)).map pairsOverFour).sum=(v.map pairsOverFour).sum:=by
  induction v with
  | nil=>rfl
  | cons a t ih=>
    by_cases h:0<a
    · simp [h,ih]
    · have e:a=0:=by omega
      simp [e,ih,pairsOverFour]

lemma prefix_room_le_actual (v:List ℕ) (q:ℕ):
    bigPairRoom (v.take q) ≤ bandCapacity (columnShape v) 4 q:=by
  let f:=pairsOverFour
  let u:=(v.take q).filter (fun a=>0<a)
  have h:u.Sublist (v.filter (fun a=>0<a)):=(List.take_sublist q v).filter _
  obtain ⟨z,p,hz⟩:=List.exists_perm_sublist h (positiveSorted_perm v)
  have sf:((positiveSorted v).map f).Pairwise (·≥·):=by
    apply List.pairwise_map.mpr
    apply (positiveSorted_sorted v).pairwise.imp
    intro a b hab;dsimp [f,pairsOverFour];omega
  have B:=sorted_subsum (hz.map f) sf
  have Q:(z.map f).length≤q:=by
    rw [List.length_map,p.length_eq]
    have H:=List.length_filter_le (fun a:ℕ=>decide (0<a)) (v.take q)
    rw [List.length_take] at H;dsimp [u];omega
  have D:bigPairRoom (v.take q)≤(((positiveSorted v).map f).take q).sum:=by
    change ((v.take q).map f).sum≤_
    rw [← drop_nonpos]
    rw [←(p.map f).sum_eq]
    exact B.trans (sub_sum (List.take_sublist_take_left Q))
  apply D.trans
  rw [←columnShape_cols v,←true_columns,List.map_map,←List.map_take,List.take_range]
  unfold bandCapacity
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (by omega)
  · intros;omega

#print axioms reserve_four
#print axioms prefix_room_le_actual
end
end KiwiLean.S0047.Marked

