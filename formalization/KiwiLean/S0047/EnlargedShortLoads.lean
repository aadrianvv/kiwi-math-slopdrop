import KiwiLean.S0047.EnlargedPairedTail

/-! Literal greedy short allocations, keeping the per-column association
needed to control the unused heights on the occupied columns, not just
the total amount or the partition of the short packet. -/
namespace KiwiLean.S0047.ShortTail
namespace Greedy

def loose : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a::xs, r => let v := min (min 4 a) r; v :: loose xs (r-v)

def pairs : List ℕ → ℕ → List ℕ
  | [], _ => []
  | [_], _ => [0]
  | _::b::xs, u => let v := min (min 4 b) u; v :: v :: pairs xs (u-v)

def cell (a v t : ℕ) := if v=0 then 0 else a-v-t

def waste : List ℕ → List ℕ → ℕ → ℕ
  | a::l, v::q, t => cell a v t + waste l q t
  | _, _, _ => 0

lemma loose_zero (xs : List ℕ) (t : ℕ) : waste xs (loose xs 0) t = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [waste,loose,cell,ih]

lemma pairs_zero : ∀ (xs : List ℕ) (t : ℕ), waste xs (pairs xs 0) t = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a::b::xs,t => by simp [pairs,waste,cell,pairs_zero xs t]

lemma loose_load : ∀ (xs : List ℕ) (r : ℕ), r ≤ (xs.map (min 4)).sum →
    Fits (loose xs r) (xs.map (min 4)) ∧ (loose xs r).sum=r
  | [],r,h => ⟨.nil,by change 0=r;simpa using (Nat.eq_zero_of_le_zero h).symm⟩
  | a::xs,r,h => by
    let v := min (min 4 a) r
    obtain ⟨F,S⟩ := loose_load xs (r-v) (by simp only [List.map_cons,List.sum_cons] at h;dsimp [v];omega)
    exact ⟨.cons (min_le_left _ _) F,by change v+(loose xs (r-v)).sum=r;rw [S];exact Nat.add_sub_of_le (min_le_right _ _)⟩

lemma pairs_load : ∀ (xs : List ℕ) (u : ℕ), xs.Pairwise (·≥·) → u ≤ alternate (xs.map (min 4)) →
    Fits (pairs xs u) (xs.map (min 4)) ∧ (pairs xs u).sum=2*u ∧
      ∀ j, 0<j → (pairs xs u).count j%2=0
  | [],u,_,h => ⟨.nil,by simp [alternate,pairs] at *;omega,by simp [pairs]⟩
  | [a],u,_,h => ⟨.cons (Nat.zero_le _) .nil,by simp [alternate,pairs] at *;omega,by intro j hj;simp [pairs,Ne.symm (ne_of_gt hj)]⟩
  | a::b::xs,u,s,h => by
    let v:=min (min 4 b) u
    have ba:= (List.pairwise_cons.mp s).1 b (by simp)
    obtain ⟨F,S,C⟩:=pairs_load xs (u-v) s.of_cons.of_cons (by change u≤min 4 b+alternate (xs.map (min 4)) at h;dsimp [v];omega)
    refine ⟨.cons ((min_le_left _ _).trans (min_le_min_left 4 ba)) (.cons (min_le_left _ _) F),?_,?_⟩
    · change v+(v+(pairs xs (u-v)).sum)=2*u;rw [S];have vu:v≤u:=min_le_right _ _;omega
    · intro j hj;change (v::v::pairs xs (u-v)).count j%2=0
      by_cases eq : v=j
      · subst j;rw [List.count_cons_self,List.count_cons_self];have e:=C v hj;omega
      · rw [List.count_cons_of_ne eq,List.count_cons_of_ne eq];exact C j hj

/-- Only one partly filled high column can occur in unpaired greedy
allocation. Each fully used height-four slot charges four units. -/
theorem loose_waste : ∀ (xs : List ℕ) (r q t : ℕ), (∀a∈xs,a≤q) →
    waste xs (loose xs r) t ≤ (r/4)*(q-4-t)+(q-1-t)
  | [],_,_,_,_ => Nat.zero_le _
  | a::xs,r,q,t,cap => by
    let v:=min (min 4 a) r
    have aq:=cap a (by simp)
    have H:=loose_waste xs (r-v) q t (fun z hz=>cap z (List.mem_cons_of_mem _ hz))
    change cell a v t + waste xs (loose xs (r-v)) t ≤ _
    by_cases zero : v=0
    · have eq:r-v=r:=by omega
      simp only [zero,cell,ite_true,Nat.zero_add,Nat.sub_zero] at H ⊢
      exact H
    · change (if v=0 then 0 else a-v-t)+_≤_
      rw [ite_eq_right zero]
      by_cases full:v=4
      · have ge:4≤r:=by dsimp [v] at full;omega
        have k:(r-v)/4+1=r/4:=by omega
        rw [←k,Nat.add_mul,Nat.one_mul];omega
      · by_cases filled:a=v
        · have e:(r-v)/4≤r/4:=by omega
          have mono:=Nat.mul_le_mul_right (q-4-t) e
          rw [filled,Nat.sub_self,Nat.zero_sub,Nat.zero_add];omega
        · have last:v=r:=by dsimp [v] at full filled ⊢;omega
          rw [last,Nat.sub_self,loose_zero];omega

#print axioms loose_waste
end Greedy
end KiwiLean.S0047.ShortTail
