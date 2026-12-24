import Mathlib.Tactic

/-! Exact per-column short-packet allocation in the all-index proof.
For an antitone list of heights clipped at four, adjacent equal pairs
waste at most four units in all (not four per pair). All smaller even
loads are attained by true per-column loads, with every nonzero height
appearing an even number of times. Odd loads need no pairing. -/
namespace KiwiLean.S0047.ShortTail

def alternate : List ℕ → ℕ
  | _::b::xs => b+alternate xs
  | _ => 0

theorem alternate_enough : ∀ (xs : List ℕ) (k : ℕ),
    xs.Pairwise (·≥·) → (∀i∈xs,i≤k) → xs.sum≤2*alternate xs+k
  | [],k,_,_ => by simp [alternate]
  | [a],k,_,h => by simpa [alternate] using h a (by simp)
  | a::b::xs,k,s,h => by
    have sb:=s.of_cons
    have H:=alternate_enough xs b sb.of_cons (List.pairwise_cons.mp sb).1
    have ha:=h a (by simp);simp only [List.sum_cons,alternate];omega

/-- Slotwise comparison, with equality of lengths built in. -/
inductive Fits : List ℕ → List ℕ → Prop
  | nil : Fits [] []
  | cons {x y xs ys} : x≤y → Fits xs ys → Fits (x::xs) (y::ys)

theorem loose_fill : ∀ (xs : List ℕ) (r : ℕ), r≤xs.sum →
    ∃ ys : List ℕ, Fits ys xs ∧ ys.sum=r
  | [],r,h => ⟨[],Fits.nil,(Nat.eq_zero_of_le_zero h).symm⟩
  | a::xs,r,h => by
    let u:=min a r
    obtain ⟨ys,F,E⟩:=loose_fill xs (r-u) (by simp only [List.sum_cons] at h;dsimp [u];omega)
    exact ⟨u::ys,Fits.cons (min_le_left _ _) F,by simp [E,u]⟩

theorem pair_fill : ∀ (xs : List ℕ) (u : ℕ), xs.Pairwise (·≥·) → u≤alternate xs →
    ∃ ys : List ℕ, Fits ys xs ∧ ys.sum=2*u ∧ ∀j,0<j → ys.count j%2=0
  | [],u,_,h => ⟨[],Fits.nil,by simp [alternate] at *;omega,by simp⟩
  | [a],u,_,h => ⟨[0],Fits.cons (Nat.zero_le _) Fits.nil,by simp [alternate] at *;omega,by intro j h;simp [Ne.symm (ne_of_gt h)]⟩
  | a::b::xs,u,s,h => by
    let v:=min b u
    have ab:b≤a:=(List.pairwise_cons.mp s).1 b (by simp)
    obtain ⟨ys,F,E,C⟩:=pair_fill xs (u-v) s.of_cons.of_cons (by change u≤b+alternate xs at h;dsimp [v];omega)
    refine ⟨v::v::ys,.cons ((min_le_left _ _).trans ab) (.cons (min_le_left _ _) F),?_,?_⟩
    · simp [E,v];omega
    · intro j hj;have z:=C j hj;by_cases e:v=j <;>simp [e,eq_comm] <;>omega

theorem Fits.bounded {xs ys : List ℕ} (H : Fits ys xs) {k : ℕ} (K : ∀i∈xs,i≤k) :
    ∀j∈ys,j≤k :=by
  induction H with
  | nil => simp
  | @cons a b xs ys h f ih =>
    intro j hj;rcases List.mem_cons.mp hj with e|e
    · exact e ▸ h.trans (K b (by simp))
    · exact ih (fun i z=>K i (List.mem_cons_of_mem _ z)) j e

/-- The selected counts are genuine per-column subloads, not a histogram
which ignores tight capacities. In even degree the only total loss is four. -/
theorem admissible_load (h : List ℕ) (r : ℕ) (ord : h.Pairwise (·≥·))
    (cap : ∀i∈h,i≤4) (room : if r%2=1 then r≤h.sum else r+4≤h.sum) :
    ∃ q : List ℕ, Fits q h ∧ q.sum=r ∧ (∀i∈q,i≤4) ∧
        (r%2=1 ∨ ∀j,0<j→q.count j%2=0) :=by
  split at room
  · rename_i odd;obtain ⟨q,H,E⟩:=loose_fill h r room
    exact ⟨q,H,E,H.bounded cap,Or.inl odd⟩
  · rename_i even;have bound:=alternate_enough h 4 ord cap
    obtain ⟨q,H,E,C⟩:=pair_fill h (r/2) ord (by omega)
    exact ⟨q,H,by omega,H.bounded cap,Or.inr C⟩

#print axioms admissible_load
end KiwiLean.S0047.ShortTail
