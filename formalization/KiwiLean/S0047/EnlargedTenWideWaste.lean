import KiwiLean.S0047.EnlargedAdaptiveShortTail

/-! Bounds at the last two dummy cuts for the four-colour index-ten
palette. When the number of sixes is odd, one unused leading slot
suffices to keep the paired algorithm away from a six-one pair. -/
namespace KiwiLean.S0047.TenWide
open ShortTail Greedy Adaptive

private theorem pair_three : ∀ (xs : List ℕ) (u : ℕ),
    xs.Pairwise (· ≥ ·) → (∀ i ∈ xs, i ≤ 6) → waste xs (pairs xs u) 3 ≤ 4
  | [],_,_,_ => by change 0 ≤ 4;decide
  | [_],_,_,_ => by change 0 ≤ 4;decide
  | a::b::xs,u,ord,cap => by
    let v := min (min 4 b) u
    have A := cap a (by simp)
    have B := cap b (by simp)
    have C := (List.pairwise_cons.mp ord.of_cons).1
    change cell a v 3+(cell b v 3+waste xs (pairs xs (u-v)) 3) ≤ 4
    by_cases large : 4 ≤ b
    · by_cases enough : 4 ≤ u
      · have E : v = 4 := by unfold v;omega
        have H := pair_three xs (u-v) ord.of_cons.of_cons (fun i hi => (C i hi).trans B)
        rw [show cell a v 3 = 0 by simp [cell,E];omega, show cell b v 3 = 0 by simp [cell,E];omega]
        omega
      · have E : u-v = 0 := by unfold v;omega
        rw [E,pairs_zero]
        unfold cell;split <;> omega
    · rw [waste_vanish xs _ 3 3 (fun i hi => (C i hi).trans (by omega)) (by decide)]
      unfold cell;split <;> omega

private theorem pair_four : ∀ (xs : List ℕ) (u : ℕ),
    xs.Pairwise (· ≥ ·) → (∀ i ∈ xs, i ≤ 6) → xs.count 6 % 2 = 0 → u%4 = 0 →
    waste xs (pairs xs u) 4 = 0
  | [],_,_,_,_,_ => rfl
  | [_],_,_,_,_,_ => rfl
  | a::b::xs,u,ord,cap,parity,even => by
    by_cases low : a ≤ 5
    · apply waste_vanish _ _ 5 4 _ (by decide)
      exact fun i hi => (List.mem_cons.mp hi).elim (fun E => E ▸ low)
        (fun h => ((List.pairwise_cons.mp ord).1 _ h).trans low)
    have A : a = 6 := by have := cap a (by simp);omega
    have C := (List.pairwise_cons.mp ord.of_cons).1
    have B : b = 6 := by
      by_contra ne
      have hb := cap b (by simp)
      have none : 6 ∉ b::xs := by
        intro h
        have h6 := (List.mem_cons.mp h).resolve_left (Ne.symm ne)
        have := C _ h6
        omega
      rw [A,List.count_cons_self,List.count_eq_zero_of_not_mem none] at parity
      contradiction
    rw [A,B,List.count_cons_self,List.count_cons_self] at parity
    by_cases z : u = 0
    · rw [z,pairs_zero]
    have v : min (min 4 b) u = 4 := by omega
    have I := pair_four xs (u-4) ord.of_cons.of_cons (fun i hi => (C i hi).trans B.le)
      (by omega) (by omega)
    simp only [pairs,v,waste,I]
    simp [cell,A,B]

private theorem loose_four : ∀ (xs : List ℕ) (r : ℕ),
    xs.Pairwise (· ≥ ·) → (∀ i ∈ xs, i ≤ 6) →
    (r%4 ≠ 1 ∨ xs.count 6 ≤ r/4) → waste xs (loose xs r) 4 = 0
  | [],_,_,_,_ => rfl
  | a::xs,r,ord,cap,ok => by
    by_cases low : a ≤ 5
    · apply waste_vanish _ _ 5 4 _ (by decide)
      exact fun i hi => (List.mem_cons.mp hi).elim (fun E => E ▸ low)
        (fun h => ((List.pairwise_cons.mp ord).1 _ h).trans low)
    have A : a = 6 := by have := cap a (by simp);omega
    rw [A,List.count_cons_self] at ok
    have tail : ∀ i ∈ xs, i ≤ 6 := fun i hi => cap i (by simp [hi])
    by_cases full : 4 ≤ r
    · have I := loose_four xs (r-4) ord.of_cons tail (by omega)
      simp [loose,waste,A,cell,min_eq_left full,I]
    · have E : min (min 4 a) r = r := by omega
      simp only [loose,E,waste,Nat.sub_self,loose_zero,Nat.add_zero,cell]
      split <;> omega

def wasteBound (r q t : ℕ) : ℕ :=
  if t = 4 then 0 else if t = 3 then 4 else tailWaste r 0 q t

private theorem pair_waste {xs : List ℕ} {u q : ℕ}
    (ord : xs.Pairwise (· ≥ ·)) (cap : ∀ i ∈ xs, i ≤ q)
    (qu : q ≤ 6) (safe : q = 6 → xs.count 6%2 = 0 ∧ u%4 = 0) (t : ℕ) :
    waste xs (pairs xs u) t ≤ wasteBound (2*u) q t := by
  have C : ∀ i ∈ xs, i ≤ 6 := fun i hi => (cap i hi).trans qu
  by_cases four : t = 4
  · subst t
    by_cases six : q = 6
    · rw [pair_four xs u ord C (safe six).1 (safe six).2];exact Nat.zero_le _
    · rw [waste_vanish xs _ q 4 cap (by omega)];exact Nat.zero_le _
  by_cases three : t = 3
  · subst t;exact pair_three xs u ord C
  have ev : 2*u%2 = 0 := by omega
  by_cases small : t+1 < q
  · simpa [wasteBound,four,three,tailWaste,small,ev] using paired_waste xs u q t ord cap
  · rw [waste_vanish xs _ q t cap (by omega)];exact Nat.zero_le _

def Loaded (xs : List ℕ) (r q : ℕ) : Prop :=
  ∃ ys : List ℕ, Fits ys (xs.map (min 4)) ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ j, 0 < j → ys.count j%2=0) ∧
    ∀ t, waste xs ys t ≤ wasteBound r q t

private theorem clipped {xs : List ℕ} (big : 30 ≤ xs.sum) (cap : ∀ i ∈ xs, i ≤ 6) :
    20 ≤ (xs.map (min 4)).sum := by
  have E := clipped_rate xs cap
  change 4*xs.sum ≤ 6*(xs.map (min 4)).sum at E
  omega

private theorem paired {xs : List ℕ} {r q : ℕ} (ru : r ≤ 17) (ev : r%2=0)
    (ord : xs.Pairwise (· ≥ ·)) (cap : ∀ i ∈ xs, i ≤ q) (qu : q ≤ 6)
    (big : 30 ≤ xs.sum) (safe : q = 6 → xs.count 6%2 = 0 ∧ r/2%4 = 0) :
    Loaded xs r q := by
  have C : ∀ i ∈ xs.map (min 4), i ≤ 4 := by
    intro i hi;obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi;exact min_le_left _ _
  have M := clipped big (fun i hi => (cap i hi).trans qu)
  have D := alternate_enough (xs.map (min 4)) 4 (ord.map (min 4) (fun _ _ h => by omega)) C
  have E : 2*(r/2) = r := by omega
  obtain ⟨F,L,P⟩ := pairs_load xs (r/2) ord (by omega)
  refine ⟨_,F,L.trans E,F.bounded C,Or.inr P,?_⟩
  intro t
  simpa only [E] using pair_waste ord cap qu safe t

theorem wide_load {xs : List ℕ} {r q : ℕ} (ru : r ≤ 17) (room : 8*q ≤ 2*r+19)
    (ord : xs.Pairwise (· ≥ ·)) (cap : ∀ i ∈ xs, i ≤ q)
    (mass : 36-r%2*q ≤ xs.sum) (last : r = 17 → xs.count 6 ≤ 4) :
    Loaded xs r q := by
  have qu : q ≤ 6 := by omega
  have C : ∀ i ∈ xs, i ≤ 6 := fun i hi => (cap i hi).trans qu
  have big : 30 ≤ xs.sum := by have := Nat.mul_le_mul_right q (by omega : r%2 ≤ 1);omega
  by_cases odd : r%2 = 1
  · have M := clipped big C
    obtain ⟨F,L⟩ := loose_load xs r (by omega)
    have U : ∀ i ∈ xs.map (min 4), i ≤ 4 := by
      intro i hi;obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi;exact min_le_left _ _
    refine ⟨_,F,L,F.bounded U,Or.inl odd,?_⟩
    intro t
    by_cases four : t = 4
    · subst t
      by_cases six : q = 6
      · have ok : r%4 ≠ 1 ∨ xs.count 6 ≤ r/4 := by
          by_cases h : r = 17
          · exact Or.inr (by rw [h];exact last h)
          · exact Or.inl (by omega)
        rw [loose_four xs r ord C ok]
        exact Nat.zero_le _
      · rw [waste_vanish xs _ q 4 cap (by omega)];exact Nat.zero_le _
    by_cases three : t = 3
    · subst t
      have W := loose_waste xs r 6 3 C
      change _ ≤ r/4*0+2 at W
      change _ ≤ 4
      omega
    by_cases small : t+1 < q
    · simpa [wasteBound,four,three,tailWaste,small,odd] using loose_waste xs r q t cap
    · rw [waste_vanish xs _ q t cap (by omega)];exact Nat.zero_le _
  have ev : r%2 = 0 := by omega
  by_cases safe : q = 6 → xs.count 6%2 = 0
  · exact paired ru ev ord cap qu big (fun e => ⟨safe e,by omega⟩)
  push Not at safe
  obtain ⟨six,ne⟩ := safe
  have E : r = 16 := by omega
  subst r q
  cases xs with
  | nil => simp at big
  | cons a xs =>
    have h : 6 ∈ a::xs := by
      by_contra n
      rw [List.count_eq_zero_of_not_mem n] at ne
      contradiction
    have A : a = 6 := by
      have ha := C a (by simp)
      rcases List.mem_cons.mp h with e|e
      · exact e.symm
      · have := (List.pairwise_cons.mp ord).1 _ e;omega
    subst a
    rw [List.count_cons_self] at ne
    change 36 ≤ 6+xs.sum at mass
    obtain ⟨ys,F,L,U,P,W⟩ := paired ru ev ord.of_cons (fun i hi => cap i (by simp [hi])) qu
      (by omega) (fun _ => ⟨by omega,rfl⟩)
    refine ⟨0::ys,.cons (Nat.zero_le _) F,by simpa using L,?_,?_,?_⟩
    · intro i hi
      obtain rfl|h := List.mem_cons.mp hi
      · decide
      · exact U i h
    · right
      intro j hj
      simpa [List.count_cons,Ne.symm (Nat.ne_of_gt hj)] using P.resolve_left (by decide) j hj
    · intro t
      simpa only [waste,cell,ite_true,Nat.zero_add] using W t

#print axioms wide_load
end KiwiLean.S0047.TenWide
