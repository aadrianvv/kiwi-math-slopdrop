import KiwiLean.S0047.EnlargedMarkedCapacity
/-! Change the dimensions of the marked band instead of assuming that
four rows and eight columns fit. Failure of its capacity forces a small
actual column prefix, with the five compulsory nonhook cells counted. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare ShortTail.Greedy Finset
open scoped BigOperators

lemma reserve_at (x y:ℕ) (v:List ℕ) (d:ℕ):
    rowPrefix (columnShape ((x+3)::(y+2)::v)) d≤rowPrefix (columnShape (x::y::v)) d+5:=by
  simp only [rowsum_columns,List.map_cons,List.sum_cons,Nat.min_def];split_ifs <;>omega

def pairAt (d a:ℕ):ℕ:=(a-d)/2
def roomAt (d:ℕ) (l:List ℕ):ℕ:=(l.map (pairAt d)).sum

lemma no_zero_cost (d:ℕ) (v:List ℕ):((v.filter (fun a=>0<a)).map (pairAt d)).sum=(v.map (pairAt d)).sum:=by
  induction v with
  | nil=>simp
  | cons a t ih=>
    by_cases h:0<a
    · simp [h,ih]
    · have e:a=0:=by omega
      simp [e,ih,pairAt]

lemma prefix_room_at (v:List ℕ) (d q:ℕ):
    roomAt d (v.take q) ≤ bandCapacity (columnShape v) d q:=by
  let f:=pairAt d
  let u:=(v.take q).filter (fun a=>0<a)
  have h:u.Sublist (v.filter (fun a=>0<a)):=(List.take_sublist q v).filter _
  obtain ⟨z,p,hz⟩:=List.exists_perm_sublist h (positiveSorted_perm v)
  have sf:((positiveSorted v).map f).Pairwise (·≥·):=by
    apply List.pairwise_map.mpr
    apply (positiveSorted_sorted v).pairwise.imp
    intro a b hab;dsimp [f,pairAt];omega
  have B:=sorted_subsum (hz.map f) sf
  have Q:(z.map f).length≤q:=by
    rw [List.length_map,p.length_eq]
    have H:=List.length_filter_le (fun a:ℕ=>decide (0<a)) (v.take q)
    rw [List.length_take] at H;dsimp [u];omega
  have D:roomAt d (v.take q)≤(((positiveSorted v).map f).take q).sum:=by
    change ((v.take q).map f).sum≤_
    rw [←no_zero_cost]
    rw [←(p.map f).sum_eq]
    exact B.trans (sub_sum (List.take_sublist_take_left Q))
  apply D.trans
  rw [←columnShape_cols v,←true_columns,List.map_map,←List.map_take,List.take_range]
  unfold bandCapacity
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (by omega)
  · intros;omega

lemma roomAt_total (l:List ℕ) (d:ℕ): l.sum≤2*roomAt d l+l.length*(d+1):=by
  induction l with
  | nil=>simp [roomAt]
  | cons a t ih=>
    change a+t.sum≤2*(pairAt d a+roomAt d t)+(t.length+1)*(d+1)
    have one:a≤2*pairAt d a+d+1:=by unfold pairAt;omega
    rw [Nat.add_mul,Nat.one_mul];omega

lemma reserve_prefix_area (x y:ℕ) (v:List ℕ) (q:ℕ):
    (((x+3)::(y+2)::v).take q).sum≤((x::y::v).take q).sum+5:=by
  cases q with
  | zero=>simp
  | succ q=>
    cases q with
    | zero=>simp
    | succ q=>simp only [List.take_succ_cons,List.sum_cons];omega

lemma marked_capacity_alternative (x y:ℕ) (v:List ℕ) (r d q:ℕ):
    r≤bandCapacity (columnShape (x::y::v)) d q ∨ (((x+3)::(y+2)::v).take q).sum≤2*r+3+q*(d+1):=by
  by_cases H:r≤roomAt d ((x::y::v).take q)
  · exact Or.inl (H.trans (prefix_room_at ..))
  · have T:=roomAt_total ((x::y::v).take q) d
    have Q:((x::y::v).take q).length≤q:=by rw [List.length_take];omega
    have F:=Nat.mul_le_mul_right (d+1) Q
    have E:=reserve_prefix_area x y v q
    exact Or.inr (by omega)

#print axioms marked_capacity_alternative
end
end KiwiLean.S0047.Marked
