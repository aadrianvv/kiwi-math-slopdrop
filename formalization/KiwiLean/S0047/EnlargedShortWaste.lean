import KiwiLean.S0047.EnlargedShortLoads

/-! The occupied-column deficit in §5, including paired allocations.
A descending run of columns of height at most three loses at most four
cells even if it ends in a partially used pair. This avoids charging
each pair independently. -/
namespace KiwiLean.S0047.ShortTail.Greedy

private lemma cell_le {x v t q : ℕ} (h : x≤q) : cell x v t ≤ q-1-t := by
  unfold cell;split <;>omega

private lemma waste_small : ∀ (xs ys : List ℕ) (t : ℕ), (∀a∈xs,a≤t) → waste xs ys t = 0
  | [],_,_,_ => rfl
  | _::_,[],_,_ => rfl
  | a::xs,v::ys,t,h => by
    have H:=waste_small xs ys t (fun z hz=>h z (List.mem_cons_of_mem _ hz))
    have D:=h a (by simp);change cell a v t + waste xs ys t=0
    rw [H,Nat.add_zero];unfold cell;split <;>omega

private lemma low_run : ∀ (xs : List ℕ) (u l t : ℕ),
    xs.Pairwise (·≥·) → l≤3 → (∀a∈xs,a≤l) → waste xs (pairs xs u) t ≤ l+1
  | [],_,_,_,_,_,_ => Nat.zero_le _
  | [_],_,_,_,_,_,_ => Nat.zero_le _
  | a::b::xs,u,l,t,ord,lim,cap => by
    let v:=min (min 4 b) u
    have aL:=cap a (by simp);have bL:=cap b (by simp)
    have ba:= (List.pairwise_cons.mp ord).1 b (by simp)
    have small:= (List.pairwise_cons.mp ord.of_cons).1
    have H:=low_run xs (u-v) b t ord.of_cons.of_cons (by omega) small
    change cell a v t+(cell b v t+waste xs (pairs xs (u-v)) t)≤_
    by_cases zero:v=0
    · simp [cell,zero] at H ⊢;omega
    · by_cases filled:v=b
      · simp only [cell,ite_eq_right zero];omega
      · have last:v=u:=by dsimp [v] at filled ⊢;omega
        rw [last,Nat.sub_self,pairs_zero,Nat.add_zero]
        have nz:u≠0:=last ▸ zero
        simp only [cell,ite_eq_right nz];omega

/-- Two possibly partial high columns suffice, no matter how many
genuinely low column pairs occur. This is the manuscript's (**) for
the even case, with the original heights and the actual chosen slots. -/
theorem paired_waste : ∀ (xs : List ℕ) (u q t : ℕ), xs.Pairwise (·≥·) → (∀a∈xs,a≤q) →
    waste xs (pairs xs u) t ≤ (2*u/4)*(q-4-t)+2*(q-1-t)+(if t<4 then 6 else 0)
  | [],_,_,_,_,_ => Nat.zero_le _
  | [_],_,_,_,_,_ => Nat.zero_le _
  | a::b::xs,u,q,t,ord,cap => by
    let v:=min (min 4 b) u
    have aq:=cap a (by simp);have bq:=cap b (by simp)
    have small:= (List.pairwise_cons.mp ord.of_cons).1
    have H:=paired_waste xs (u-v) q t ord.of_cons.of_cons (fun z hz=>cap z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
    change cell a v t+(cell b v t+waste xs (pairs xs (u-v)) t)≤_
    by_cases high:4≤b
    · by_cases deep:4≤u
      · have eq:v=4:=by dsimp [v];omega
        have quo:2*(u-v)/4+2=2*u/4:=by omega
        have ea:cell a v t≤q-4-t:=by rw [eq];simp [cell];omega
        have eb:cell b v t≤q-4-t:=by rw [eq];simp [cell];omega
        rw [←quo,Nat.add_mul];omega
      · have last:v=u:=by dsimp [v];omega
        rw [last,Nat.sub_self,pairs_zero,Nat.add_zero]
        have A:=cell_le (v:=u) (t:=t) aq;have B:=cell_le (v:=u) (t:=t) bq;omega
    · have low:=low_run xs (u-v) b t ord.of_cons.of_cons (by omega) small
      have A:=cell_le (v:=v) (t:=t) aq
      have B:=cell_le (v:=v) (t:=t) (show b≤3 by omega)
      by_cases ht:t<4
      · rw [ite_eq_left ht];omega
      · have Z:=waste_small xs (pairs xs (u-v)) t (fun z hz=>(small z hz).trans (by omega))
        rw [ite_eq_right ht,Z,Nat.add_zero];omega

#print axioms paired_waste
end KiwiLean.S0047.ShortTail.Greedy
