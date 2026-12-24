import KiwiLean.S0047.EnlargedDemandPalette

/-! Exact real demands in the low-row-sum twisted allocation. The four
marked colours come solely from the top two columns; the third column
is supplied as one ordinary row of length m-2. -/
namespace KiwiLean.S0047.ShortTail.Demand
open OAI.Saxl Finset
open scoped BigOperators

def marked (m r:ℕ) := four (2*m-1+r-r%2)
def other (m:ℕ) := (m-2)::middle 3 (m-6)

lemma sum_get (l:List ℕ) : (∑i:Fin l.length,l.get i)=l.sum:=by
  rw [←List.sum_ofFn];exact congrArg List.sum (List.ofFn_get _)

theorem low_palette {m r:ℕ} (hm:22≤m) (R:2*r≤3*m+4) :
    (marked m r).length=4 ∧
    (marked m r).length+(other m).length+(m-6)%2=2*m-7 ∧
    (marked m r).sum + (other m).sum +6+r%2=triangle m+r ∧
    (∀v∈marked m r,2≤v ∧ v≤m-2) ∧ (∀v∈other m,2≤v ∧ v≤m-2) :=by
  let l:=m-6
  have E:3+l+3=m:=by dsimp [l];omega
  have M:=middle_mass 3 l;have L:=middle_len 3 l
  have tri:triangle m=triangle (3+l)+(3+l+1)+(3+l+2)+(3+l+3):=by
    rw [←E,show 3+l+3=3+l+1+1+1 by omega,triangle_succ,triangle_succ,triangle_succ]
  have N:triangle 3=6:=by decide
  refine ⟨rfl,?_,?_,?_,?_⟩
  · change 4+((middle 3 l).length+1)+l%2=2*m-7;omega
  · rw [marked,four_sum];change _+((m-2)+(middle 3 l).sum)+6+r%2=triangle m+r;omega
  · intro v hv;obtain ⟨lo,hi⟩:=four_bounds hv;omega
  · intro v hv;rw [other,List.mem_cons] at hv;rcases hv with rfl|sub
    · omega
    · obtain ⟨lo,hi⟩:=middle_bounds 3 l v sub;omega

#print axioms low_palette
end KiwiLean.S0047.ShortTail.Demand
