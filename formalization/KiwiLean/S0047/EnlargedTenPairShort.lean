import KiwiLean.S0047.EnlargedTenPairTall

/-! If there are too few tall columns to receive the standard loads,
fill every tall column to four and pair the remainder in a tail of
height at most three. This also bounds the dummy cuts by the width. -/
namespace KiwiLean.S0047.TenWide.PairCuts
open ShortTail Greedy Adaptive TwelveResidual

private theorem waste_low (t : ℕ) : ∀ (l ys : List ℕ), (∀ i ∈ l, i ≤ 3) →
    waste l ys t ≤ (2-t)*l.length
  | [],_,_ => by simp [waste]
  | _::_,[],_ => by simp [waste]
  | x::xs,y::ys,H => by
    have X := H x (by simp)
    have I := waste_low t xs ys (fun i hi => H i (by simp [hi]))
    rw [waste,List.length_cons,Nat.mul_succ]
    unfold cell
    split <;> omega

private theorem fill (l ys : List ℕ) (cap : ∀ i ∈ l, i ≤ 3)
    (F : Fits ys (l.map (min 4))) (t : ℕ) :
    ∀ ps : List ℕ, (∀ i ∈ ps, 4 ≤ i ∧ i ≤ 7) →
      let Y := List.replicate ps.length 4 ++ ys
      Fits Y ((ps++l).map (min 4)) ∧ (∀ i ∈ remain (ps++l) Y, i ≤ 3) ∧
        waste (ps++l) Y t ≤ (3-t)*ps.length + (2-t)*l.length
  | [],_ => by
    simpa only [List.length_nil,List.replicate_zero,List.nil_append,Nat.mul_zero,Nat.zero_add]
      using And.intro F (And.intro (remain_data F 3 cap).2 (waste_low t l ys cap))
  | x::xs,H => by
    obtain ⟨xl,xu⟩ := H x (by simp)
    obtain ⟨A,B,C⟩ := fill l ys cap F t xs (fun i hi => H _ (by simp [hi]))
    simp only [List.length_cons,List.replicate_succ,List.cons_append,List.map_cons,
      remain,List.forall_mem_cons,waste,Nat.mul_succ]
    exact ⟨.cons (by omega) A,⟨by omega,B⟩,by simp only [cell];split <;> omega⟩

private theorem short {r : ℕ} (rp : 11 ≤ r) (ru : r ≤ 17)
    (ps l : List ℕ) (len : ps.length < (loads r).length)
    (head : ∀ i ∈ ps, 4 ≤ i ∧ i ≤ 7) (cap : ∀ i ∈ l, i ≤ 3)
    (ord : l.Pairwise (· ≥ ·)) (width : ps.length+l.length ≤ 13)
    (mass : 42-r%2*7 ≤ ps.sum+l.sum) : Data (ps++l) r := by
  obtain ⟨_,L,_,_,V⟩ := load_bounds rp ru
  have K := V _ len
  have S : ps.sum ≤ 7*ps.length := by
    clear len width K mass
    induction ps with
    | nil => simp
    | cons x xs ih =>
      have := (head x (by simp)).2
      have := ih (fun i hi => head _ (by simp [hi]))
      rw [List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have E : l.map (min 4) = l := by
    conv_rhs => rw [←List.map_id l]
    exact List.map_congr_left (fun i hi => min_eq_right ((cap i hi).trans (by decide)))
  obtain ⟨ys,F,M,U,P⟩ := admissible_load l (r-4*ps.length) ord
    (fun i hi => (cap i hi).trans (by decide)) (by split <;> omega)
  have f : Fits ys (l.map (min 4)) := by rwa [E]
  obtain ⟨G,B,_⟩ := fill l ys cap f 0 ps head
  let Y := List.replicate ps.length 4 ++ ys
  have T : Y.sum = r := by simp [Y];omega
  refine ⟨Y,G,T,G.bounded (by intro i hi;obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi;exact min_le_left _ _),
    ?_,?_⟩
  · rcases P with odd|even
    · exact Or.inl (by omega)
    · right
      intro i hi hu
      simpa only [Y,List.count_append,List.count_replicate,beq_iff_eq,
        show 4 ≠ i by omega,ite_false,Nat.zero_add] using even i hi
  intro t ht
  have D := tables ⟨r-11,by omega⟩ ⟨t,by omega⟩
  simp only [Nat.sub_add_cancel rp] at D
  refine ⟨?_,?_⟩
  · have A := D.2.2.1 ⟨ps.length,by omega⟩ K
    have R := (fill l ys cap f t ps head).2.2
    exact (Nat.add_le_add (R.trans (Nat.add_le_add (le_refl _)
      (Nat.mul_le_mul_left _ (by omega : l.length ≤ 13-ps.length)))) (le_refl _)).trans A
  · apply D.2.2.2.trans
    have m := (remain_data G 7 (by
      intro i hi
      rcases List.mem_append.mp hi with a|a
      · exact (head i a).2
      · exact (cap i a).trans (by decide))).1
    change (remain (ps++l) Y).sum + Y.sum = (ps++l).sum at m
    rw [T,List.sum_append] at m
    exact Nat.add_le_add (le_refl _) (Third.clip_le _ (by decide : 0 < 3) B (by omega))

theorem split_slots : ∀ (xs : List ℕ) (n : ℕ), xs.Pairwise (· ≥ ·) →
    ∃ ps l : List ℕ, xs = ps++l ∧ (∀ i ∈ ps, 4 ≤ i) ∧
      (ps.length = n ∨ ps.length < n ∧ ∀ i ∈ l, i ≤ 3)
  | xs,0,_ => ⟨[],xs,rfl,by simp,Or.inl rfl⟩
  | [],n+1,_ => ⟨[],[],rfl,by simp,Or.inr ⟨by simp,by simp⟩⟩
  | x::xs,n+1,ord => by
    by_cases small : x ≤ 3
    · refine ⟨[],x::xs,rfl,by simp,Or.inr ⟨by simp,?_⟩⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact small
      exact ((List.pairwise_cons.mp ord).1 _ h).trans small
    obtain ⟨ps,l,E,H,Q⟩ := split_slots xs n ord.of_cons
    refine ⟨x::ps,l,by rw [E,List.cons_append],by rw [List.forall_mem_cons];exact ⟨by omega,H⟩,?_⟩
    simpa only [List.length_cons,Nat.succ.injEq,Nat.succ_lt_succ_iff] using Q

theorem data {r : ℕ} (rp : 11 ≤ r) (ru : r ≤ 17) (xs : List ℕ)
    (ord : xs.Pairwise (· ≥ ·)) (cap : ∀ i ∈ xs, i ≤ 7)
    (width : xs.length ≤ 13) (mass : 42-r%2*7 ≤ xs.sum) : Data xs r := by
  obtain ⟨ps,l,rfl,H,T⟩ := split_slots xs (loads r).length ord
  rw [List.length_append] at width
  rw [List.sum_append] at mass
  obtain ⟨_,O,P⟩ := List.pairwise_append.mp ord
  have head : ∀ i ∈ ps, 4 ≤ i ∧ i ≤ 7 := fun i hi =>
    ⟨H _ hi,cap _ (List.mem_append_left _ hi)⟩
  rcases T with len|⟨len,low⟩
  · cases l with
    | nil => exact tall rp ru (by decide : 4 ≤ 4) (by decide) ps [] len head (by simp) mass
    | cons a l =>
      have ah := cap a (by simp)
      refine tall rp ru (le_max_left 4 a) (by omega) ps _ len ?_ ?_ mass
      · exact fun i hi => ⟨max_le (H _ hi) (P _ hi _ (by simp)),(head _ hi).2⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact le_max_right _ _
      exact ((List.pairwise_cons.mp O).1 _ h).trans (le_max_right _ _)
  · exact short rp ru ps l len head low O width mass

#print axioms data
end KiwiLean.S0047.TenWide.PairCuts
