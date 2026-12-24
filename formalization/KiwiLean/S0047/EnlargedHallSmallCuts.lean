import KiwiLean.S0047.EnlargedTailRoom

/-! Actual residual allocations in the final all-index proof. The two
gates use finite integer estimates, including r=1 where a smooth worst-case
inequality is false by one and the first column pays for the missing cell. -/
namespace KiwiLean.S0047.ShortTail
open OAI.Saxl

theorem dense_tail_after_exclusion {m r p:ℕ} (xs:List ℕ) (hm:22≤m) (hr:2*r≤3*m+4)
    (p4:4≤p) (hp:8*p≤2*r+43) (ord:xs.Pairwise (·≥·)) (cap:∀i∈xs,i≤p)
    (area:(staircase m).card≤xs.sum+43+p) :
    ∃ ys:List ℕ,Fits ys (xs.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
        (r%2=1 ∨ ∀j,0<j→ys.count j%2=0):=by
  have P:8*p≤3*m+47:=by omega
  have prod:16*(p*(r+8))≤(3*m+47)*(3*m+20):=by
    calc 16*(p*(r+8))=(8*p)*(2*(r+8)):=by ring
         _ ≤ _:=Nat.mul_le_mul P (by omega)
  have cut:p*(r+4)≤4*xs.sum:=by
    nlinarith only [prod,Nat.mul_le_mul_left m hm,staircase_card_double m,hm,area]
  have clip:=clip_budget xs p4 cap
  have room:r+4≤(xs.map (min 4)).sum:=Nat.le_of_mul_le_mul_left (le_trans cut clip) (by omega)
  apply admissible_load
  · exact ord.map (min 4) (fun _ _ h=>by omega)
  · intro j hj;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hj;apply min_le_left
  · split <;>omega

lemma clip_budget_general (xs:List ℕ) {t q:ℕ} (ht:t≤q) (cap:∀i∈xs,i≤q) :
    t*xs.sum≤q*(xs.map (min t)).sum:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have h:=cap x (by simp)
    have H:=ih (fun i z=>cap i (List.mem_cons_of_mem _ z))
    have atom:t*x≤q*min t x:=by
      rcases le_total x t with lo|hi
      · rw [min_eq_right lo];exact Nat.mul_le_mul_right _ ht
      · rw [min_eq_left hi,Nat.mul_comm q t];exact Nat.mul_le_mul_left _ h
    simp only [List.sum_cons,List.map_cons,Nat.mul_add];omega

lemma low_threshold {m r q A:ℕ} (hm:22≤m) (hr:0<r) (hq:2*q≤m+1)
    (a:(staircase m).card+r≤A+2*m+4) :
    q*(m-4)≤A+1 ∧ (q≤7→q*(m-4)≤A):=by
  obtain ⟨v,e⟩:=Nat.exists_eq_add_of_le (show 4≤m by omega)
  subst m
  have rem:4+v-4=v:=by omega
  rw [rem]
  have sz:=staircase_card_double (4+v)
  constructor
  · have mult:=Nat.mul_le_mul_right v hq
    nlinarith only [mult,hr,a,sz]
  · intro small
    have Q:=Nat.mul_le_mul_right v small
    have H:=Nat.mul_le_mul_left v (show 18≤v by omega)
    nlinarith only [Q,H,a,sz,hr]

/-- Every small colour cut has a full t units of spare capacity, enough
even if all t colours from a subset lose access to one designated column. -/
theorem low_small_hall {m r t q x y z u:ℕ} (xs:List ℕ) (hm:22≤m) (hr:0<r)
    (tq:t≤q) (hq:2*q≤m+1) (xsq:∀i∈xs,i≤q) (a:(staircase m).card+r≤xs.sum+2*m+4)
    (first:q-7≤x) (yq:q≤y) (zq:q≤z) (uq:q≤u) :
    (m-2)*t+t≤((x::y::z::u::xs).map (min t)).sum:=by
  by_cases tz:t=0
  · simp [tz]
  have qp:0<q:=by omega
  have clip:=clip_budget_general xs tq xsq
  have ⟨general,small⟩:=low_threshold hm hr hq a
  let C:=(xs.map (min t)).sum
  change t*xs.sum≤q*C at clip
  simp only [List.map_cons,List.sum_cons,min_eq_left (le_trans tq yq),
    min_eq_left (le_trans tq zq),min_eq_left (le_trans tq uq)]
  by_cases qs:q≤7
  · have mul:=Nat.mul_le_mul_right t (small qs)
    have H:(m-4)*t≤C:=Nat.le_of_mul_le_mul_left (by nlinarith only [mul,clip] : q*((m-4)*t)≤q*C) qp
    have e:(m-2)*t=(m-4)*t+2*t:=by rw [show m-2=(m-4)+2 by omega,Nat.add_mul]
    rw [e];change _≤_+(_+(_+(_+C)));omega
  · have mul:=Nat.mul_le_mul_right t general
    have H:(m-4)*t≤C+1:=Nat.le_of_mul_le_mul_left (by nlinarith only [mul,clip,tq] : q*((m-4)*t)≤q*(C+1)) qp
    have e:(m-2)*t=(m-4)*t+2*t:=by rw [show m-2=(m-4)+2 by omega,Nat.add_mul]
    rw [e];change _≤_+(_+(_+(_+C)));omega

#print axioms dense_tail_after_exclusion
#print axioms low_small_hall
end KiwiLean.S0047.ShortTail
