import KiwiLean.S0047.EnlargedHallSmallCuts

/-! The infinite-index part of the complementary enlarged-staircase band.
These uniformly quantified estimates are algebraic inequalities, not
checks at selected parameter values. The usable bottom index can be fixed
at floor(m/4), so choosing the least admissible k is unnecessary here. -/
namespace KiwiLean.S0047.ShortTail
open OAI.Saxl

private lemma fourth_moment_bounds {m k:ℕ} (hm:101≤m) (kq:k=m/4) :
    25≤k ∧ 4*k≤m ∧ m≤4*k+3 ∧ 32*(staircase k).card≤m*m+4*m ∧
        16*k+11*m+463≤8*(staircase k).card:=by
  have B:25≤k:=by omega
  have K:4*k≤m:=by omega
  have J:m≤4*k+3:=by omega
  have cs:=staircase_card_double k
  have lower:=Nat.mul_le_mul_right k B
  have upper:=Nat.mul_le_mul K K
  exact ⟨B,K,J,by nlinarith only [cs,upper,K],by nlinarith only [cs,lower,J,B]⟩

theorem admissible_large_index {m r p S:ℕ} (hm:101≤m) (R:2*r≤3*m+4)
    (SS:S=2*r+43) (P:8*p≤S) :
    let k:=m/4
    8≤k ∧ k≤m-2 ∧ p+4≤(staircase k).card-2*k ∧
      S-2*m+p+5≤(staircase k).card-2*k ∧ p<2*m-2*k-1:=by
  obtain ⟨b,K,_,_,U⟩:=fourth_moment_bounds hm (rfl:m/4=m/4)
  dsimp;omega

lemma high_large_tail_area {m r p:ℕ} (hm:101≤m) (R:2*r≤3*m+4) (P:8*p≤3*m+47) :
    (m-1)*p+r+43≤(staircase m).card:=by
  have m1:m-1+1=m:=by omega
  have mp:=Nat.mul_le_mul_left (m-1) P
  have E:(m-1)*m+m=m*m:=by rw [←Nat.add_one_mul,m1]
  have F:(m-1)*47+47=m*47:=by rw [←Nat.add_one_mul,m1]
  have M:=Nat.mul_le_mul_left m hm
  nlinarith only [staircase_card_double m,mp,E,F,M,R,hm]

/-- Every subset of at most the eighth-column height has enough room
from the actual residual tail *alone*. The eight leading columns are
not called upon in the large-index proof. -/
theorem high_large_small_cut {m r p q t:ℕ} (xs:List ℕ) (hm:101≤m) (R:2*r≤3*m+4)
    (P:8*p≤3*m+47) (qp:q≤p) (tq:t≤q) (qs:∀i∈xs,i≤q)
    (area:(staircase m).card≤xs.sum+r+43+q) :
    (m-2)*t≤(xs.map (min t)).sum:=by
  by_cases zero:q=0
  · have z:t=0:=by omega
    simp [z]
  have A:=high_large_tail_area hm R P
  have mono:=Nat.mul_le_mul_left (m-1) qp
  have mq:(m-2)*q+q=(m-1)*q:=by rw [←Nat.add_one_mul,show m-2+1=m-1 by omega]
  have B:(m-2)*q≤xs.sum:=by omega
  have mul:=Nat.mul_le_mul_right t B
  have clip:=clip_budget_general xs tq qs
  exact Nat.le_of_mul_le_mul_left (by nlinarith only [mul,clip] : q*((m-2)*t)≤q*(xs.map (min t)).sum) (by omega)

/-- For dummy-containing cuts, the integral grouped-tail excess estimate
of the manuscript is paid entirely by the omitted colours. A still
stronger bound is shown with no +r credit on the total available demand. -/
theorem high_large_dummy_excess {m r p q t:ℕ} (hm:101≤m) (R:2*r≤3*m+4)
    (P:8*p≤3*m+47) (qp:q≤p) (h:t+1≤q) :
    (r/4+2)*(q-1-t)+6+(m-2)*t+(staircase (m/4)).card+1≤(staircase m).card:=by
  obtain ⟨_,_,_,K,_⟩:=fourth_moment_bounds hm (rfl:m/4=m/4)
  let a:=q-1-t
  have cap:8*a+8*t≤3*m+39:=by dsimp [a];omega
  have u:8*(r/4+2)≤3*m+20:=by omega
  have prod:=Nat.mul_le_mul_right (8*a) u
  have total:=Nat.mul_le_mul_left (3*m+20) cap
  have tmax:8*t≤3*m+39:=by omega
  have m5:5*m-36+36=5*m:=by omega
  have cross:=Nat.mul_le_mul_left (5*m-36) tmax
  have C:(5*m-36)*t+36*t=5*m*t:=by rw [←Nat.add_mul,m5]
  have C':(5*m-36)*m+36*m=5*m*m:=by rw [←Nat.add_mul,m5]
  have mid:(m-2)*t+2*t=m*t:=by rw [←Nat.add_mul,show m-2+2=m by omega]
  have M:=Nat.mul_le_mul_left m hm
  change (r/4+2)*a+6+(m-2)*t+(staircase (m/4)).card+1≤(staircase m).card
  nlinarith only [prod,total,cross,C,C',mid,m5,K,staircase_card_double m,M,hm]

#print axioms admissible_large_index
#print axioms high_large_small_cut
#print axioms high_large_dummy_excess
end KiwiLean.S0047.ShortTail
