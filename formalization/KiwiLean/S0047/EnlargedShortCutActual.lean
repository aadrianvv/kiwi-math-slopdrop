import KiwiLean.S0047.EnlargedShortWaste
import KiwiLean.S0047.EnlargedHighIndexCuts
import Mathlib.Data.Fintype.BigOperators

/-! No independent short-packet choices in different Hall cuts: the same
deterministic tableau heights leave enough omitted real colour demand
for every subset, simultaneously. This is the second, dummy-containing
family of cuts in the large-index proof. -/
namespace KiwiLean.S0047.ShortTail.Greedy
open OAI.Saxl Finset
open scoped BigOperators

lemma waste_vanish : ∀ (xs ys : List ℕ) (q t : ℕ), (∀a∈xs,a≤q) → q≤t+1 → waste xs ys t=0
  | [],_,_,_,_,_ => rfl
  | _::_,[],_,_,_,_ => rfl
  | a::xs,v::ys,q,t,cap,h => by
    have H:=waste_vanish xs ys q t (fun x z=>cap x (List.mem_cons_of_mem _ z)) h
    have L:=cap a (by simp);change cell a v t + waste xs ys t=0
    rw [H,Nat.add_zero];unfold cell;split <;>omega

theorem one_load_all_cuts (xs : List ℕ) (r q : ℕ) (ord : xs.Pairwise (·≥·))
    (cap : ∀x∈xs,x≤q) (room : r+4≤(xs.map (min 4)).sum) :
    ∃ ys : List ℕ, Fits ys (xs.map (min 4)) ∧ ys.sum=r ∧
      (∀i∈ys,i≤4) ∧ (r%2=1 ∨ ∀j,0<j→ys.count j%2=0) ∧
      ∀ t, waste xs ys t ≤ (r/4+2)*(q-1-t)+6 :=by
  have C:∀i∈xs.map (min 4),i≤4:=by
    intro i hi;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hi;exact min_le_left _ _
  have M (t:ℕ):(r/4)*(q-4-t)≤(r/4)*(q-1-t):=Nat.mul_le_mul_left _ (by omega)
  by_cases odd:r%2=1
  · obtain ⟨F,E⟩:=loose_load xs r (by omega)
    refine ⟨_,F,E,F.bounded C,Or.inl odd,fun t=>?_⟩
    have W:=loose_waste xs r q t cap;have :=M t;rw [Nat.add_mul];omega
  · have R:=alternate_enough (xs.map (min 4)) 4 (ord.map (min 4) (fun _ _ h=>by omega)) C
    obtain ⟨F,E,P⟩:=pairs_load xs (r/2) ord (by omega)
    have er:2*(r/2)=r:=by omega
    rw [er] at E
    refine ⟨_,F,E,F.bounded C,Or.inr P,fun t=>?_⟩
    have W:=paired_waste xs (r/2) q t ord cap
    rw [er] at W;rw [Nat.add_mul];have :=M t;split at W <;>omega

/-- On the real columns of the original tail, for every real colour
subset the total occupied-column excess is covered by the omitted
demands. Unfilled high columns do not spuriously consume reserve. -/
theorem actual_dummy_all {D m r p q : ℕ} (hm:101≤m) (R:2*r≤3*m+4)
    (P:8*p≤3*m+47) (qp:q≤p) (xs:List ℕ) (ord:xs.Pairwise (·≥·))
    (cap:∀a∈xs,a≤q) (room:r+4≤(xs.map (min 4)).sum)
    (a:Fin D→ℕ) (amax:∀i,a i≤m-2) (mass:(staircase m).card≤(∑i,a i)+(staircase (m/4)).card+1) :
    ∃ys:List ℕ,Fits ys (xs.map (min 4)) ∧ ys.sum=r ∧
      (∀i∈ys,i≤4) ∧ (r%2=1 ∨ ∀j,0<j→ys.count j%2=0) ∧
      ∀T:Finset (Fin D),waste xs ys T.card ≤ ∑i∈Tᶜ,a i :=by
  obtain ⟨ys,F,E,B,Z,W⟩:=one_load_all_cuts xs r q ord cap room
  refine ⟨ys,F,E,B,Z,fun T=>?_⟩
  by_cases lo:T.card+1≤q
  · have cov:=high_large_dummy_excess hm R P qp lo
    have L:(∑i∈T,a i)≤(m-2)*T.card:=calc
      _ ≤ ∑ _i∈T,(m-2) := sum_le_sum (fun i _=>amax i)
      _ = _ := by simp [Nat.mul_comm]
    have A:=T.sum_add_sum_compl a
    have C:=W T.card
    omega
  · rw [waste_vanish xs ys q T.card cap (by omega)]
    exact Nat.zero_le _

#print axioms actual_dummy_all
end KiwiLean.S0047.ShortTail.Greedy
