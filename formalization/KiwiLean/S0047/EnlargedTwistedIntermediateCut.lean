import KiwiLean.S0047.EnlargedTwistedIntermediateCutCheck

namespace KiwiLean.S0047.ShortTail
open OAI.Saxl Finset
open scoped BigOperators

lemma intermediate_three_excess {m D t q x y z loss:ℕ} (hm:10≤m)
    (sat:q+7≤D) (slots:2*m≤D+8) (qt:q<t)
    (tD:t≤D) (_qmax:2*q≤m+1) (xD:x≤D) (yD:y≤D) (zD:z≤D)
    (s:x+y+z+q≤2*m-3) (lose:loss≤4) (off:q+4≤t→loss=0) :
    (x-t)+(y-t)+(z-t)+loss≤2*(D-t):=by
  by_cases h:loss=0 <;> by_cases X:t≤x <;> by_cases Y:t≤y <;> by_cases Z:t≤z <;> omega

theorem intermediate_forbidden_cut {m D r t a demand q x y z u c:ℕ} (ys:List ℕ)
    (hm:ColumnLR.IntermediateIndex m) (odd:m%2=1→2*r<m+1)
    (even:m%2=0→2*r<3*m+6) (hr:0<r) (hq:q≤(2*m+3)/4)
    (slots:2*m≤D+8) (sat:q+7≤D) (tD:t≤D) (a4:a≤4) (at_le:a≤t)
    (bl:t-a≤(Demand.other m).length)
    (first:q-7≤x) (qy:q≤y) (qz:q≤z) (uEq:u=q) (cq:c≤q) (ysq:∀j∈ys,j≤q)
    (top:x+y+z+q≤2*m-3) (xD:x≤D) (yD:y≤D) (zD:z≤D)
    (area:triangle m+r-2*m-3-r%2≤(c::ys).sum)
    (dmax:demand≤exactCutBound (Demand.marked m r) a+exactCutBound (Demand.other m) (t-a))
    (zeroDemand:t=0→demand=0)
    (rest:demand+2*(D-t)≤x+y+z+u+c+ys.sum) :
    demand≤min t x+min t y+min t z+min t u+min (t-a) c+(ys.map (min t)).sum:=by
  let loss:=min t c-min (t-a) c
  have cut:min t c=min (t-a) c+loss:=by dsimp [loss];omega
  have loseA:loss≤a:=by dsimp [loss];omega
  have off:q+4≤t→loss=0:=by dsimp [loss];omega
  have hm10 : 10≤m := by unfold ColumnLR.IntermediateIndex at hm;omega
  by_cases zero:t=0
  · rw [zeroDemand zero]; exact Nat.zero_le _
  by_cases small:t≤q
  · have qp:0<q:=by omega
    let C:=((c::ys).map (min t)).sum
    have clip:=clip_budget_general (c::ys) small (by simpa [cq] using ysq)
    change t*(c::ys).sum≤q*C at clip
    have ar:=Nat.mul_le_mul_left t area
    have numeric:=intermediate_small_cut_numeric hm odd even hr qp (by omega:0<t) hq small at_le a4 bl
    have dm:=Nat.mul_le_mul_left q (show demand+loss≤exactCutBound (Demand.marked m r) a+
      exactCutBound (Demand.other m) (t-a)+a from by omega)
    have fst:min t (q-7)≤min t x:=min_le_min_left t first
    have H:q*(demand+loss)<q*(C+3*t+min t x+1):=by
      nlinarith only [numeric,dm,clip,ar,Nat.mul_le_mul_left q fst]
    have B:demand+loss≤C+3*t+min t x:=by
      by_contra! h
      have h' := Nat.mul_le_mul_left q h
      change q*(C+3*t+min t x+1)≤q*(demand+loss) at h'
      exact (not_lt_of_ge h') H
    simp only [C,List.map_cons,List.sum_cons] at B
    rw [min_eq_left (le_trans small qy),min_eq_left (le_trans small qz),uEq,min_eq_left small]
    omega
  · have e:=intermediate_three_excess hm10 sat slots (lt_of_not_ge small) tD (by omega:2*q≤m+1) xD yD zD top (by omega:loss≤4) off
    rw [tail_uncapped ys (fun j hj=>le_trans (ysq j hj) (by omega))]
    omega

end KiwiLean.S0047.ShortTail
