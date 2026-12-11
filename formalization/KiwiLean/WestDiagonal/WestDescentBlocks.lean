import KiwiLean.WestDiagonal.WestOuterLayer

namespace KiwiLean.Wave56_7

def descentBit (a b : ℕ) : ℕ := if b < a then 1 else 0

def boundaryDesc (l r : List ℕ) : ℕ :=
  match l.getLast?, r.head? with
  | some a, some b => descentBit a b
  | _, _ => 0

theorem westDescents_append (l r : List ℕ) :
    westDescents (l++r) = westDescents l + westDescents r + boundaryDesc l r := by
  induction l with
  | nil => simp [westDescents,boundaryDesc]
  | cons a l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => simp [westDescents,boundaryDesc]
      | cons b r =>
        rw [List.singleton_append,westDescents_step]
        change _ = 0 + westDescents (b::r) + descentBit a b
        simp [descentBit]
    | cons b l =>
      have H : (a::b::l).getLast? = (b::l).getLast? := rfl
      have H' : boundaryDesc (a::b::l) r = boundaryDesc (b::l) r := by simp only [boundaryDesc,H]
      simp only [List.cons_append]
      rw [westDescents_step]
      change westDescents (b :: l ++ r) + _ = _
      rw [ih,westDescents_step,H']
      omega

theorem westDescents_snoc (l : List ℕ) (a : ℕ) :
    westDescents (l++[a]) = westDescents l + boundaryDesc l [a] := by
  rw [westDescents_append]
  rfl

theorem desc_prepend_larger {r : List ℕ} {a : ℕ}
    (h : ∀ b ∈ r, b < a) :
    westDescents (a::r) = westDescents r + (if r = [] then 0 else 1) := by
  cases r with
  | nil => rfl
  | cons b r =>
    rw [westDescents_step]
    simp [h b (by simp)]

theorem boundary_tail_high {l : List ℕ} {a : ℕ} (H : ∀ x ∈ l, x ≤ a) :
    boundaryDesc l [a] = 0 := by
  cases h : l.getLast? with
  | none => simp [boundaryDesc,h]
  | some x =>
    obtain ⟨z,hz⟩ := List.getLast?_eq_some_iff.mp h
    have H' := H x (by simp [hz])
    simp [boundaryDesc,descentBit,h,not_lt_of_ge H']

theorem boundary_high_head {r : List ℕ} {a : ℕ} (H : ∀ x ∈ r, x < a) :
    boundaryDesc [a] r = if r = [] then 0 else 1 := by
  cases r with
  | nil => simp [boundaryDesc]
  | cons x r => simp [boundaryDesc,descentBit,H x (by simp)]

/-- Contracting an adjacent pair of distinguished large labels into a
single large label creates just their internal comparison. -/
theorem westDescents_contract_high_pair (l r : List ℕ) (a b c : ℕ)
    (hL : ∀ x ∈ l, x ≤ a ∧ x ≤ c) (hR : ∀ x ∈ r, x < b ∧ x < c) :
    westDescents (l++a::b::r) = westDescents (l++c::r) + descentBit a b := by
  have E (u : ℕ) (v : List ℕ) (hu : ∀ x ∈ l, x ≤ u) :
      boundaryDesc l (u::v) = 0 := by
    change boundaryDesc l [u] = 0
    exact boundary_tail_high hu
  rw [westDescents_append l (a::b::r),westDescents_append l (c::r),
    E _ _ (fun x hx => (hL x hx).1),E _ _ (fun x hx => (hL x hx).2),
    westDescents_step,desc_prepend_larger (fun x hx => (hR x hx).1),
    desc_prepend_larger (fun x hx => (hR x hx).2)]
  unfold descentBit
  omega

/-- Two nonadjacent marked large labels can be swapped without changing
the descent count. Every neighbor of either label is smaller. -/
theorem westDescents_swap_separated_high (l g r : List ℕ) (a b : ℕ) (hg : g ≠ [])
    (h : ∀ x ∈ l++g++r, x < a ∧ x < b) :
    westDescents (l++a::(g++b::r)) = westDescents (l++b::(g++a::r)) := by
  have hL (x) (hx : x ∈ l) : x < a ∧ x < b := h x (List.mem_append_left _ (List.mem_append_left _ hx))
  have hG (x) (hx : x ∈ g) : x < a ∧ x < b := h x (List.mem_append_left _ (List.mem_append_right _ hx))
  have hR (x) (hx : x ∈ r) : x < a ∧ x < b := h x (List.mem_append_right _ hx)
  have H (l' t : List ℕ) (z : ℕ) (hz : ∀ x ∈ l', x ≤ z) : boundaryDesc l' (z::t) = 0 := by
    change boundaryDesc l' [z] = 0
    exact boundary_tail_high hz
  cases g with
  | nil => exact (hg rfl).elim
  | cons c g =>
    have Hca := hG c (by simp)
    rw [westDescents_append l (a::(c::g++b::r)),westDescents_append l (b::(c::g++a::r)),
      H _ _ _ (fun x hx => (hL x hx).1.le),H _ _ _ (fun x hx => (hL x hx).2.le)]
    simp only [List.cons_append]
    rw [westDescents_step,westDescents_step]
    change westDescents l + (westDescents ((c::g)++b::r) + _) + _ = _
    have He : westDescents ((c::g)++b::r) = westDescents (c::g) + westDescents (b::r) := by
      rw [westDescents_append,H _ _ _ (fun x hx => (hG x hx).2.le),Nat.add_zero]
    have Hf : westDescents ((c::g)++a::r) = westDescents (c::g) + westDescents (a::r) := by
      rw [westDescents_append,H _ _ _ (fun x hx => (hG x hx).1.le),Nat.add_zero]
    change westDescents (c::(g++a::r)) = _ at Hf
    rw [He,Hf,desc_prepend_larger (fun x hx => (hR x hx).1),
      desc_prepend_larger (fun x hx => (hR x hx).2)]
    simp [Hca.1,Hca.2]

#print axioms westDescents_contract_high_pair
#print axioms westDescents_swap_separated_high
end KiwiLean.Wave56_7
