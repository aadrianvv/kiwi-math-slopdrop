import KiwiLean.S0047.EnlargedMediumDemands
import KiwiLean.S0047.EnlargedHallSmallCuts

/-! Real-colour small cuts with the actual eighth-column height q.
Six leading columns are untouched; at most 3 and 2 cells were reserved
from the other two. -/
namespace KiwiLean.S0047.ShortTail.Medium
noncomputable section
open OAI.Saxl Finset

lemma ceilDiv_le {a b c:ℕ} (hb:0<b) (h:a≤b*c) : ceilDiv a b≤c:=by
  change (a+b-1)/b≤c
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hb).2
  rw [Nat.add_one_mul];rw [Nat.mul_comm b c] at h;omega

lemma residual_bound (xs:List ℕ) {m r q t:ℕ} (tq:t≤q) (cap:∀i∈xs,i≤q) (area:boundMass m r≤xs.sum+r%2*q):
    t*boundMass m r≤q*((xs.map (min t)).sum+r%2*t):=by
  have C:=clip_budget_general xs tq cap
  have H:=Nat.mul_le_mul_left t area
  nlinarith only [H,C]

lemma raw_head (hs:List ℕ) {q t h₁ h₂:ℕ} (len:hs.length=6) (A:q≤h₁) (B:q≤h₂) (H:∀x∈hs,q≤x) (tq:t≤q) :
  let l:=(h₁-3)::(h₂-2)::hs
  6*t+(t-3)+(t-2)≤(l.map (min t)).sum ∧ (t+3≤q → 8*t≤(l.map (min t)).sum) :=by
  have repeated:(hs.map (min t)).sum=hs.length*t:=by
    clear len
    induction hs with
    | nil=>simp
    | cons h xs IH=>
      have X:=H h (by simp)
      rw [List.map_cons,List.sum_cons,IH (fun a z=>H a (List.mem_cons_of_mem _ z)),List.length_cons,Nat.add_one_mul,min_eq_left (by omega)]
      omega
  change 6*t+(t-3)+(t-2) ≤ min t (h₁-3)+(min t (h₂-2)+(hs.map (min t)).sum) ∧
    (t+3≤q → 8*t ≤ min t (h₁-3)+(min t (h₂-2)+(hs.map (min t)).sum))
  rw [repeated,len]
  omega

theorem actual_real_small {m r q t h₁ h₂:ℕ} (lo:22≤m) (hi:m≤100) (R:r≤radius m) (tpos:0<t) (tq:t≤q) (qp:q≤heightBound r)
    (td:t≤colours m) (hs xs:List ℕ) (len:hs.length=6) (A:q≤h₁) (B:q≤h₂) (H:∀x∈hs,q≤x)
    (cap:∀x∈xs,x≤q) (area:boundMass m r≤xs.sum+r%2*q) :
    demandBound m r t≤((((h₁-3)::(h₂-2)::hs)++xs).map (min t)).sum:=by
  let head:=(h₁-3)::(h₂-2)::hs
  let C:=(xs.map (min t)).sum;let U:=(head.map (min t)).sum
  obtain ⟨one,two⟩:=raw_head hs len A B H tq
  change 6*t+(t-3)+(t-2)≤U at one
  change t+3≤q→8*t≤U at two
  have Z:=residual_bound xs tq cap area
  change t*boundMass m r≤q*(C+r%2*t) at Z
  rw [List.map_append,List.sum_append]
  change demandBound m r t≤U+C
  have K:=every_parameter lo hi R
  have gate:fast m r ∨ ∀x∈List.range (heightBound r+1),realFit m r x=true:=by
    simp only [good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at K;tauto
  rcases gate with fast|cert
  · have lb:demandBound m r t≤(m-2)*t:=by
      by_cases sp:m=22 ∧ r=35
      · rcases sp with ⟨rfl,rfl⟩;exfalso;exact (by decide : ¬Medium.fast 22 35) fast
      · simp [demandBound,sp]
    unfold Medium.fast at fast
    have Q:=Nat.mul_le_mul_left (m-8+r%2) qp
    have L:=Nat.mul_le_mul_left t (Q.trans fast)
    have V: q*((m-8)*t)≤q*C:=by nlinarith only [Z,L]
    have bound:=(Nat.le_of_mul_le_mul_left V (by omega:0<q))
    have six:(m-2)*t=(m-8)*t+6*t:=by rw [←Nat.add_mul,show m-8+6=m-2 by omega]
    omega
  · have CP:=cert t (List.mem_range.mpr (by omega))
    simp only [realFit,decide_eq_true_eq] at CP
    have D:=CP.resolve_left (by omega);have F:=D.resolve_left (by omega)
    by_cases large:t+3≤q
    · have Cb:=ceilDiv_le (show 0<heightBound r by omega) (Z.trans (Nat.mul_le_mul_right _ qp))
      have F':=F.2 (by omega:t+3≤heightBound r)
      unfold farCap at F';have t8:=two large;omega
    · have qle:q≤min (heightBound r) (t+2):=by omega
      have Cb:=ceilDiv_le (show 0<min (heightBound r) (t+2) by omega) (Z.trans (Nat.mul_le_mul_right _ qle))
      have F':=F.1;unfold nearCap at F';omega

#print axioms actual_real_small
end
end KiwiLean.S0047.ShortTail.Medium
