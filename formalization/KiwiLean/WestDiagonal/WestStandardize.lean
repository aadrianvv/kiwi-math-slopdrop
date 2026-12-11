import KiwiLean.WestDiagonal.WestDescentBlocks

namespace KiwiLean.Wave56_7

/-- Descents survive relabeling by an order-isomorphism on the alphabet
of the word. No monotonicity on labels outside that alphabet is needed. -/
theorem westDescents_map_rel {f : Nat → Nat} {w : List Nat}
    (h : ∀ a ∈ w, ∀ b ∈ w, (f b < f a ↔ b < a)) :
    westDescents (w.map f) = westDescents w := by
  induction w with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      have hr : ∀ c ∈ b::r, ∀ d ∈ b::r, (f d < f c ↔ d < c) :=
        fun c hc d hd => h c (List.mem_cons_of_mem _ hc) d (List.mem_cons_of_mem _ hd)
      have hd : (f b < f a) ↔ b < a := h a (by simp) b (by simp)
      simp only [List.map_cons]
      rw [westDescents_step,westDescents_step]
      simp only [hd]
      have E := ih hr
      rw [List.map_cons] at E
      rw [E]

/-- Splitting at the largest label gives exactly one cross descent if
and only if the block to its right is nonempty. -/
theorem westDescents_split_largest (l r : List Nat) (m : Nat)
    (hl : ∀ a ∈ l, a ≤ m) (hr : ∀ b ∈ r, b < m) :
    westDescents (l++m::r) =
      westDescents l + westDescents r + (if r=[] then 0 else 1) := by
  rw [westDescents_append,desc_prepend_larger hr]
  have h : boundaryDesc l (m::r) = 0 := boundary_tail_high hl
  rw [h]
  omega

#print axioms westDescents_map_rel
#print axioms westDescents_split_largest
end KiwiLean.Wave56_7
