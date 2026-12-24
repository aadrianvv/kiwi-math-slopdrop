import KiwiLean.S0047.EnlargedPairedTail
import OAI.RepresentationTheory.Saxl.Basic

/-! No asymptotic rounding or load-density hypothesis in the low-first-four
part of the enlarged argument. After at most two tail columns are forbidden,
the *actual* clipped tail can fill the short factor, including the even
pairing condition. This verifies the tail step, not the subsequent Hall cuts. -/
namespace KiwiLean.S0047.ShortTail
open OAI.Saxl

lemma clip_budget (xs:List ℕ) {p:ℕ} (p4:4≤p) (cap:∀i∈xs,i≤p) :
    4*xs.sum≤p*(xs.map (min 4)).sum:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have h:=cap x (by simp)
    have H:=ih (fun i z=>cap i (List.mem_cons_of_mem _ z))
    have atom:4*x≤p*min 4 x:=by
      rcases le_total x 4 with lo|hi
      · rw [min_eq_right lo];exact Nat.mul_le_mul_right _ p4
      · rw [min_eq_left hi,Nat.mul_comm p 4];exact Nat.mul_le_mul_left _ h
    simp only [List.sum_cons,List.map_cons,Nat.mul_add]
    omega

lemma after_two_tail_exclusions {m r p a:ℕ} (hm:22≤m) (hr:2*r≤3*m+4) (hp:2*p≤m+1)
    (area:(staircase m).card+2*r≤a+2*m+3+2*p) :
    p*(r+4)≤4*a :=by
  have prod : 4*(p*r)≤(m+1)*(3*m+4):=by
    calc 4*(p*r)=(2*p)*(2*r):=by ring
         _ ≤ _:=Nat.mul_le_mul hp hr
  have sq:=Nat.mul_le_mul_left m hm
  have sz:=staircase_card_double m
  nlinarith only [prod,sq,sz,hm,area,hp,Nat.zero_le r]

theorem low_tail_after_exclusions {m r p:ℕ} (xs:List ℕ) (hm:22≤m) (hr:2*r≤3*m+4)
    (p4:4≤p) (hp:2*p≤m+1) (ord:xs.Pairwise (·≥·)) (cap:∀i∈xs,i≤p)
    (area:(staircase m).card+2*r≤xs.sum+2*m+3+2*p) :
    ∃ ys:List ℕ,Fits ys (xs.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
        (r%2=1 ∨ ∀j,0<j→ys.count j%2=0):=by
  have clip:=clip_budget xs p4 cap
  have req:=after_two_tail_exclusions hm hr hp area
  have room:r+4≤(xs.map (min 4)).sum:=by
    exact Nat.le_of_mul_le_mul_left (le_trans req clip) (by omega)
  apply admissible_load
  · exact ord.map (min 4) (fun _ _ h=>by omega)
  · intro j hj;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hj;apply min_le_left
  · split <;>omega

#print axioms low_tail_after_exclusions
end KiwiLean.S0047.ShortTail
