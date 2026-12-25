import KiwiLean.S0047.EnlargedTenSixCuts

/-! Realizing the final load profiles. Four or fewer tall columns
are filled entirely to four, so every residual capacity is at most
five. Otherwise the five active slots use the pivot table. -/
namespace KiwiLean.S0047.TenWide.Six
open Adaptive ShortTail Greedy TwelveResidual

private theorem padded (l : List ℕ) : ∀ (ps ys : List ℕ), ps.length = ys.length →
    (∀ i ∈ ps, 4 ≤ i) → (∀ i ∈ ys, i ≤ 4) →
    let Y := ys++List.replicate l.length 0
    Fits Y ((ps++l).map (min 4)) ∧ remain (ps++l) Y = remain ps ys++l
  | [],[],_,_,_ => Third.zero_tail l
  | [],_::_,len,_,_ => by simp at len
  | _::_,[],len,_,_ => by simp at len
  | x::ps,y::ys,len,U,V => by
    have xl := U x (by simp)
    have yu := V y (by simp)
    obtain ⟨F,R⟩ := padded l ps ys (by simpa using len)
      (fun i hi => U _ (by simp [hi])) (fun i hi => V _ (by simp [hi]))
    simp only [List.cons_append,List.map_cons,remain,R]
    exact ⟨.cons (by omega) F,trivial⟩

private theorem tall {r q : ℕ} (rp : 16 ≤ r) (ru : r ≤ 17) (qu : q ≤ 9)
    (ps l top : List ℕ) (len : ps.length = 5)
    (head : ∀ i ∈ ps, 4 ≤ i ∧ i ≤ q) (cap : ∀ i ∈ l, i ≤ 8)
    (ord : ps.Pairwise (· ≥ ·)) (floor : ∀ i ∈ ps, ∀ j ∈ l, i ≥ j)
    (T : Ready r q top (ps.sum+l.sum)) : Data r top (ps++l) := by
  have E : ps.length = (loads r).length := by rw [len];unfold loads;split <;> rfl
  have U : ∀ i ∈ loads r, i ≤ 4 := by unfold loads;split <;> decide
  obtain ⟨F,R⟩ := padded l ps (loads r) E (fun i hi => (head i hi).1) U
  refine ⟨_,F,?_,?_,?_⟩
  · have S : (loads r).sum = r := by interval_cases r <;> decide
    simp [S]
  · by_cases even : r = 16
    · right
      intro i hi hu
      simp only [even,List.count_append,List.count_replicate,beq_iff_eq,
        show 0 ≠ i by omega,ite_false,Nat.add_zero]
      interval_cases i <;> decide
    exact .inl (by omega)
  intro t ht
  rw [R]
  obtain _|⟨x,_|⟨m,ps⟩⟩ := ps
  · simp at len
  · simp at len
  have H := (List.pairwise_cons.mp ord).1 _ (by simp : m ∈ m::ps)
  have B := (List.pairwise_cons.mp ord.of_cons).1
  obtain ⟨ml,mu⟩ := head m (by simp)
  have xu := (head x (by simp)).2
  let h := max 4 (l.foldr max 0)
  have upper (k : ℕ) (K : ∀ i ∈ l, i ≤ k) : l.foldr max 0 ≤ k := by
    clear cap floor F R T
    induction l with
    | nil => simp
    | cons a l ih =>
      exact max_le (K _ (by simp)) (ih (fun i hi => K _ (by simp [hi])))
  have low : 4 ≤ h := le_max_left _ _
  have small : h ≤ 8 := max_le (by decide) (upper 8 cap)
  have bound : ∀ i ∈ m::ps, h ≤ i := by
    intro i hi
    have E := List.mem_cons_of_mem x hi
    exact max_le (head _ E).1 (upper i (floor _ E))
  have hl : ∀ i ∈ l, i ≤ h := by
    intro i hi
    apply le_trans _ (le_max_right _ _)
    clear cap floor F R T bound low small upper h
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      rcases List.mem_cons.mp hi with rfl|e
      · exact le_max_left _ _
      exact (ih e).trans (le_max_right _ _)
  have hm := bound m (by simp)
  apply ((T t ht).2 h m low small hm mu).trans
  apply Nat.add_le_add (le_refl _)
  apply step_bound low hm H xu qu ps l (by simpa using len)
    (fun i hi => ⟨bound _ (by simp [hi]),B _ hi⟩) hl
  simp only [List.sum_cons];omega

private theorem fill (l ys : List ℕ) (cap : ∀ i ∈ l, i ≤ 3)
    (F : Fits ys (l.map (min 4))) :
    ∀ ps : List ℕ, (∀ i ∈ ps, 4 ≤ i ∧ i ≤ 9) →
      let Y := List.replicate ps.length 4 ++ ys
      Fits Y ((ps++l).map (min 4)) ∧ (∀ i ∈ remain (ps++l) Y, i ≤ 5)
  | [],_ => by
    exact ⟨F,fun i hi => ((remain_data F 3 cap).2 _ hi).trans (by decide)⟩
  | x::xs,H => by
    obtain ⟨xl,xu⟩ := H x (by simp)
    obtain ⟨A,B⟩ := fill l ys cap F xs (fun i hi => H _ (by simp [hi]))
    simp only [List.length_cons,List.replicate_succ,List.cons_append,List.map_cons,
      remain,List.forall_mem_cons]
    exact ⟨.cons (by omega) A,by omega,B⟩

private theorem short {r q : ℕ} (rp : 16 ≤ r) (ru : r ≤ 17)
    (ps l top : List ℕ) (len : ps.length < 5)
    (head : ∀ i ∈ ps, 4 ≤ i ∧ i ≤ 9) (cap : ∀ i ∈ l, i ≤ 3)
    (ord : l.Pairwise (· ≥ ·)) (mass : 42 ≤ ps.sum+l.sum)
    (T : Ready r q top (ps.sum+l.sum)) : Data r top (ps++l) := by
  have S : ps.sum ≤ 9*ps.length := by
    clear len mass T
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
  obtain ⟨G,B⟩ := fill l ys cap f ps head
  let Y := List.replicate ps.length 4 ++ ys
  have A : Y.sum = r := by simp [Y];omega
  refine ⟨Y,G,A,?_,?_⟩
  · rcases P with odd|even
    · exact Or.inl (by omega)
    right
    intro i hi hu
    simpa only [Y,List.count_append,List.count_replicate,beq_iff_eq,
      show 4 ≠ i by omega,ite_false,Nat.zero_add] using even i hi
  intro t ht
  apply (T t ht).1.trans
  have m := (remain_data G 9 (by
    intro i hi
    rcases List.mem_append.mp hi with a|a
    · exact (head i a).2
    · exact (cap i a).trans (by decide))).1
  change (remain (ps++l) Y).sum + Y.sum = (ps++l).sum at m
  rw [A,List.sum_append] at m
  exact Nat.add_le_add (le_refl _) (Third.clip_le _ (by decide : 0 < 5) B (by omega))

theorem data {r q : ℕ} (rp : 16 ≤ r) (ru : r ≤ 17) (qu : q ≤ 9)
    (xs top : List ℕ) (ord : xs.Pairwise (· ≥ ·)) (cap : ∀ i ∈ xs, i ≤ q)
    (mass : 42 ≤ xs.sum) (few : 9 ∈ xs → xs.sum ≤ 53)
    (T : Ready r q top xs.sum) : Data r top xs := by
  obtain ⟨ps,l,rfl,H,J⟩ := PairCuts.split_slots xs 5 ord
  rw [List.sum_append] at T mass
  obtain ⟨A,O,P⟩ := List.pairwise_append.mp ord
  have head : ∀ i ∈ ps, 4 ≤ i ∧ i ≤ q := fun i hi =>
    ⟨H _ hi,cap _ (List.mem_append_left _ hi)⟩
  rcases J with len|⟨len,low⟩
  · apply tall rp ru qu ps l top len head _ A P T
    intro j hj
    have ju := cap j (List.mem_append_right _ hj)
    by_contra! h
    have eq : j = 9 := by omega
    have S := few (by rw [←eq];exact List.mem_append_right _ hj)
    rw [List.sum_append] at S
    have K := List.le_sum_of_mem hj
    have D : ∀ i ∈ ps, 9 ≤ i := fun i hi => by rw [←eq];exact P _ hi j hj
    have R : 9*ps.length ≤ ps.sum := by
      clear len H S T A P head mass few ord cap
      induction ps with
      | nil => simp
      | cons x xs ih =>
        have := D x (by simp)
        have := ih (fun i hi => D _ (by simp [hi]))
        rw [List.sum_cons,List.length_cons,Nat.mul_succ]
        omega
    rw [len] at R
    omega
  · exact short rp ru ps l top len (fun i hi => ⟨H _ hi, (head _ hi).2.trans qu⟩) low O mass T

#print axioms data
end KiwiLean.S0047.TenWide.Six
