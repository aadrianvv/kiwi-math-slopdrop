import KiwiLean.S0047.EnlargedHallSmallCuts

/-! All subset ranks in the low-first-four-row regime of the enlarged
construction. In the actual parity case four top colours are forbidden on
one tail column; the restricted rank is proved, not replaced by ordinary
unrestricted Hall or a maximum-demand surrogate. -/
namespace KiwiLean.S0047.ShortTail
open OAI.Saxl

lemma tail_uncapped (xs:List ℕ) {t:ℕ} (H:∀j∈xs,j≤t) : (xs.map (min t)).sum=xs.sum:=by
  induction xs with
  | nil=>rfl
  | cons u xs ih=>
    rw [List.map_cons,List.sum_cons,List.sum_cons,ih (fun j hj=>H j (List.mem_cons_of_mem _ hj)),min_eq_right (H u (by simp))]

lemma three_excess_gate {m D t q x y z loss:ℕ} (hm:22≤m) (slots:2*m≤D+8) (qt:q<t)
    (tD:t≤D) (qmax:2*q≤m+1) (xD:x≤D) (yD:y≤D) (zD:z≤D)
    (s:x+y+z+q≤2*m-3) (lose:loss≤4) (off:q+4≤t→loss=0) :
    (x-t)+(y-t)+(z-t)+loss≤2*(D-t):=by
  by_cases h:loss=0 <;> by_cases X:t≤x <;> by_cases Y:t≤y <;> by_cases Z:t≤z <;> omega

/-- t is the size of a chosen subset of real colours, a its number of
large-pair colours. c is the designated parity column. Setting a=0 handles
the no-parity case with the same exact, integral formula. The right side
is precisely the capacity of that subset, not an asymptotic lower bound. -/
theorem low_forbidden_cut {m D r t a demand q x y z u c:ℕ} (ys:List ℕ)
    (hm:22≤m) (hr:0<r) (hq:2*q≤m+1) (slots:2*m≤D+8) (tD:t≤D) (a4:a≤4)
    (first:q-7≤x) (qy:q≤y) (qz:q≤z) (uEq:u=q) (cq:c≤q) (ysq:∀j∈ys,j≤q)
    (top:x+y+z+q≤2*m-3) (xD:x≤D) (yD:y≤D) (zD:z≤D)
    (area:(staircase m).card+r≤(c::ys).sum+2*m+4)
    (dmax:demand≤(m-2)*t) (rest:demand+2*(D-t)≤x+y+z+u+c+ys.sum) :
    demand≤min t x+min t y+min t z+min t u+min (t-a) c+(ys.map (min t)).sum:=by
  let loss:=min t c-min (t-a) c
  have cut:min t c=min (t-a) c+loss:=by dsimp [loss];omega
  have lose:loss≤4:=by dsimp [loss];omega
  have tlose:loss≤t:=by dsimp [loss];omega
  have off:q+4≤t→loss=0:=by dsimp [loss];omega
  by_cases small:t≤q
  · have H:=low_small_hall (c::ys) hm hr small hq (by simpa [cq] using ysq) area first qy qz uEq.ge
    simp only [List.map_cons,List.sum_cons] at H;omega
  · have e:=three_excess_gate hm slots (lt_of_not_ge small) tD hq xD yD zD top lose off
    rw [tail_uncapped ys (fun j hj=>le_trans (ysq j hj) (by omega))]
    omega

#print axioms low_forbidden_cut
end KiwiLean.S0047.ShortTail
