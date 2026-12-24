import KiwiLean.S0047.EnlargedMediumArithmetic

/-! The only palette not bounded throughout by the crude maximum
demand (m-2)t is the single degree pair m=22,r=35. Certify the
sum of the largest t actual colours, not just a numerical array. -/
namespace KiwiLean.S0047.ShortTail.Medium
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators

lemma threshold_sum {D:ℕ} (a: Fin D→ℕ) (T:Finset (Fin D)) (c:ℕ) :
  (∑i∈T,a i)≤T.card*c+∑i:Fin D,(a i-c) :=by
  calc
    _ ≤ ∑i∈T,(c+(a i-c)) :=sum_le_sum (fun i _=>by omega)
    _ = T.card*c+∑i∈T,(a i-c) :=by rw [sum_add_distrib];simp
    _ ≤ _ :=Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _=>Nat.zero_le _)) _

def twentyTwo := Demand.palette 22 (bottom 22) 35
def threshold (t:ℕ) := sorted22[t-1]?.getD 20

def literalExcess (t:ℕ) := (twentyTwo.map (fun v=>v-t)).sum

lemma actual_excess (t:ℕ) : (∑i:Fin twentyTwo.length,(twentyTwo.get i-t))=literalExcess t:=by
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map twentyTwo (fun x=>x-t))

set_option maxHeartbeats 1500000 in
theorem tiny_layer_sum : ∀j:Fin 14,
  j.val*threshold j + literalExcess (threshold j)=(sorted22.take j.val).sum:=by
  decide +kernel

theorem actual_demand {m r:ℕ} (lo:22≤m) (hi:m≤100) (R:r≤radius m)
    (T: Finset (Fin (Demand.palette m (bottom m) r).length)) :
    (∑i∈T,(Demand.palette m (bottom m) r).get i)≤demandBound m r T.card :=by
  by_cases special:m=22 ∧ r=35
  · rcases special with ⟨rfl,rfl⟩
    change (∑i∈T,twentyTwo.get i)≤_
    have N:twentyTwo.length=13:=by decide
    have H:T.card≤twentyTwo.length:=by simpa only [Finset.card_univ,Fintype.card_fin,twentyTwo] using T.card_le_univ
    have j: T.card<14:=by omega
    let x:Fin 14:=⟨T.card,j⟩
    have V:=threshold_sum twentyTwo.get T (threshold x)
    rw [actual_excess] at V
    have Hx:=tiny_layer_sum x
    change T.card*threshold x+literalExcess (threshold x)=(sorted22.take T.card).sum at Hx
    change (∑i∈T,twentyTwo.get i)≤(sorted22.take T.card).sum
    exact V.trans_eq Hx
  · have K:=every_parameter lo hi R
    have geom:8≤bottom m ∧ bottom m≤m-2:=by
      simp only [good,Bool.and_eq_true,decide_eq_true_eq] at K;tauto
    have R3:2*r≤3*m+4:=by
      unfold radius at R;split at R <;>omega
    have val:=(Demand.real_palette lo geom.1 geom.2 R3).2.2
    rw [demandBound,ite_eq_right special]
    calc
      _ ≤ ∑_i∈T,(m-2):=sum_le_sum (fun i _=>(val _ (List.get_mem ..)).2)
      _ = _ :=by simp [Nat.mul_comm]

#print axioms actual_demand
end
end KiwiLean.S0047.ShortTail.Medium
