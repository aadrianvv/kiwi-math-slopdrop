import KiwiLean.S0047.ParityIndex
import Mathlib.Data.Fintype.BigOperators

/-! The exact four balanced colours used by each adjacent two-column
packet, the possible unpaired column, and the top parity-corrected packet.
These are the manuscript's real demands, in their unsorted physical order. -/
namespace KiwiLean.S0047.ShortTail.Demand
open OAI.Saxl Finset
open scoped BigOperators

def four (a:ℕ) : List ℕ := [(a+3)/4,(a+2)/4,(a+1)/4,a/4]

lemma four_sum (a:ℕ) : (four a).sum=a:=by
  simp only [four,List.sum_cons,List.sum_nil,Nat.add_zero];omega

lemma four_bounds {a v:ℕ} (h:v∈four a) : a/4≤v ∧ v≤(a+3)/4:=by
  simp [four] at h;omega

def middle (k:ℕ) : ℕ→List ℕ
  | 0=>[]
  | 1=>[k+1]
  | l+2=>four (2*(k+l)+3)++middle k l

lemma middle_len (k:ℕ) : ∀ l,(middle k l).length+l%2=2*l
  | 0=>by simp [middle]
  | 1=>by simp [middle]
  | l+2=>by
    have H:=middle_len k l
    rw [middle,List.length_append];change 4+(middle k l).length+(l+2)%2=2*(l+2);omega

lemma middle_mass (k:ℕ) : ∀ l,(middle k l).sum+triangle k=triangle (k+l)
  | 0=>by simp [middle]
  | 1=>by simp [middle,triangle_succ,Nat.add_comm]
  | l+2=>by
    have H:=middle_mass k l
    rw [middle,List.sum_append,four_sum,show k+(l+2)=k+l+1+1 by omega,triangle_succ,triangle_succ]
    omega

lemma middle_bounds (k:ℕ) : ∀ l,∀v∈middle k l,(k+1)/2≤v ∧ v≤k+l
  | 0,v,h=>by simp [middle] at h
  | 1,v,h=>by
    have e:v=k+1:=by simpa [middle] using h
    omega
  | l+2,v,h=>by
    rw [middle,List.mem_append] at h
    rcases h with hf|hm
    · obtain ⟨L,U⟩:=four_bounds hf;omega
    · obtain ⟨L,U⟩:=middle_bounds k l v hm;omega

def palette (m k r:ℕ) := middle k (m-k-2)++four (2*m-1+r-r%2)

theorem real_palette {m k r:ℕ} (big:22≤m) (_kh:8≤k) (fit:k≤m-2)
    (R:2*r≤3*m+4) :
    (palette m k r).length+(m-k-2)%2=2*m-2*k ∧
    (palette m k r).sum+triangle k+r%2=triangle m+r ∧
    ∀v∈palette m k r, (k+1)/2≤v ∧ v≤m-2 :=by
  let l:=m-k-2
  have E:k+l+2=m:=by dsimp [l];omega
  have L:=middle_len k l;have M:=middle_mass k l
  have recur:triangle m=triangle (k+l)+(k+l+1)+(k+l+2):=by
    rw [←E,show k+l+2=k+l+1+1 by omega,triangle_succ,triangle_succ]
  refine ⟨?_,?_,?_⟩
  · rw [palette,List.length_append]
    change (middle k l).length+4+l%2=2*m-2*k;omega
  · rw [palette,List.sum_append,four_sum]
    change (middle k l).sum+(2*m-1+r-r%2)+triangle k+r%2=triangle m+r;omega
  · intro v h
    rw [palette,List.mem_append] at h
    rcases h with left|right
    · have X:=middle_bounds k l v left;omega
    · have X:=four_bounds right;omega

lemma palette_as_fin (m k r:ℕ) :
    (∑i:Fin (palette m k r).length,(palette m k r).get i)=(palette m k r).sum:=by
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_get _)

#print axioms real_palette
end KiwiLean.S0047.ShortTail.Demand
