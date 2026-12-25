import KiwiLean.S0047.EnlargedTwelveResidualTransfer

/-! Arrange all active columns between two inactive margins. This is
the prefix argument of EnlargedBandSrcSpechtColumnClearance specialized
to length 23, verified directly against the two clearance equations. -/
namespace KiwiLean.S0047.TwelveResidual

private theorem split_free {d : ℕ} (xs : List (ℕ × ℕ))
    (cap : ∀ p ∈ xs, p.1 ≤ d) (k : ℕ) (mass : k ≤ (xs.map Prod.fst).sum) :
    ∃ a b, xs = a++b ∧ k ≤ (a.map Prod.fst).sum ∧ (a.map Prod.fst).sum ≤ k+(d-1) := by
  induction xs generalizing k with
  | nil =>
    simp only [List.map_nil,List.sum_nil] at mass
    exact ⟨[],[],rfl,mass,Nat.zero_le _⟩
  | cons p xs ih =>
    have h := cap p (by simp)
    simp only [List.map_cons,List.sum_cons] at mass
    by_cases zero : k = 0
    · exact ⟨[],p::xs,rfl,by simp [zero],Nat.zero_le _⟩
    by_cases enough : k ≤ p.1
    · exact ⟨[p],xs,rfl,by simpa using enough,by simp;omega⟩
    obtain ⟨a,b,E,L,U⟩ := ih (fun q hq => cap q (by simp [hq])) (k-p.1) (by omega)
    exact ⟨p::a,b,by rw [E];rfl,by simp;omega,by simp;omega⟩

private theorem padded_clear (a b c : List (ℕ × ℕ))
    (zero : ∀ p ∈ a++c, p.2 = 0) (left : 4 ≤ (a.map Prod.fst).sum)
    (right : (a.map Prod.fst).sum+(b.map Prod.fst).sum+4 ≤ 23) :
    Clearance (a++b++c) := by
  intro check nil cons
  have shift (xs ys : List (ℕ × ℕ)) (i : ℕ) :
      check (xs++ys) i = (check xs i && check ys (i+(xs.map Prod.fst).sum)) := by
    induction xs generalizing i with
    | nil => simp [nil]
    | cons p xs ih =>
      obtain ⟨u,v⟩ := p
      simp only [List.cons_append,List.map_cons,List.sum_cons,cons,ih,Nat.add_assoc,Bool.and_assoc]
  have clear (xs : List (ℕ × ℕ)) (i : ℕ)
      (z : ∀ p ∈ xs, p.2 = 0) : check xs i = true := by
    induction xs generalizing i with
    | nil => exact nil _
    | cons p xs ih =>
      obtain ⟨u,v⟩ := p
      have e : v = 0 := z (u,v) (by simp)
      rw [cons,ih _ (fun p hp => z _ (by simp [hp]))]
      simp [e]
  have fit (xs : List (ℕ × ℕ)) (i : ℕ) (L : 4 ≤ i)
      (R : i+(xs.map Prod.fst).sum+4 ≤ 23) : check xs i = true := by
    induction xs generalizing i with
    | nil => exact nil _
    | cons p xs ih =>
      obtain ⟨u,v⟩ := p
      simp only [List.map_cons,List.sum_cons] at R
      rw [cons,ih _ (by omega) (by omega)]
      simp [L,show i+u+4 ≤ 23 by omega]
  rw [shift,shift,clear a _ (fun p h => zero p (List.mem_append_left _ h)),
      clear c _ (fun p h => zero p (List.mem_append_right _ h)),Nat.zero_add,fit b _ left right]
  rfl

theorem band_order (ps : List (ℕ × ℕ)) (d q : ℕ) (dp : 1 ≤ d) (clear : d*q+7+d ≤ 23)
    (size : (ps.map Prod.fst).sum = 23)
    (cap : ∀ p ∈ ps, p.1 ≤ d)
    (count : (ps.map Prod.snd).countP (fun n => decide (0<n)) ≤ q) :
    ∃ ts, List.Perm ts ps ∧ Clearance ts := by
  let active := ps.filter (fun p => decide (0 < p.2))
  let free := ps.filter (fun p => !(decide (0 < p.2)))
  have perm : (active++free).Perm ps := List.filter_append_perm _ ps
  have n : active.length ≤ q := by
    simpa only [active,List.countP_eq_length_filter,List.filter_map,List.length_map,Function.comp_def] using count
  have budget : (active.map Prod.fst).sum ≤ d*q := by
    have H : ∀ p ∈ active, p.1 ≤ d := fun p hp => cap p (List.mem_filter.mp hp).1
    have T : (active.map Prod.fst).sum ≤ d*active.length := by
      generalize active = xs at H ⊢
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have A := H x (by simp)
        have B := ih (fun y hy => H y (by simp [hy]))
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
        omega
    exact T.trans (Nat.mul_le_mul_left d n)
  have total := (perm.map Prod.fst).sum_eq.trans size
  rw [List.map_append,List.sum_append] at total
  obtain ⟨a,c,E,L,U⟩ := split_free free (fun p hp => cap p (List.mem_filter.mp hp).1) 4 (by omega)
  refine ⟨a++active++c,?_,padded_clear a active c ?_ L (by omega)⟩
  · apply List.Perm.trans _ perm
    rw [E,← List.append_assoc]
    exact List.Perm.append_right c List.perm_append_comm
  · rw [← E]
    intro p hp
    have h := (List.mem_filter.mp hp).2
    simpa using h

#print axioms band_order
end KiwiLean.S0047.TwelveResidual
