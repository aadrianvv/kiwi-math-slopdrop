import Mathlib

/-! Place the lower rows successively into adjacent intervals of lengths
z_i. The merged top list starts at their total endpoint. These are the
partial sums of the n gaps in the chamber encoding. -/
namespace KiwiLean.P6b.Chamber
open Finset
noncomputable section

variable {I : Type} [Fintype I] [LinearOrder I]

def start (d : I → ℕ) (i : I) := ∑ j ∈ univ.filter (fun j ↦ j < i), d j

private theorem start_le (d : I → ℕ) (i : I) {S : Finset I}
    (h : ∀ j, j ≤ i → j ∈ S) : start d i + d i ≤ ∑ j ∈ S, d j := by
  let T := univ.filter (fun j ↦ j < i)
  have hi : i ∉ T := by simp [T]
  have sub : insert i T ⊆ S := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact h _ le_rfl
    · exact h _ (mem_filter.mp hj).2.le
  calc
    _ = ∑ j ∈ insert i T, d j := by rw [sum_insert hi,add_comm]; rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ Nat.zero_le _)

theorem start_total (d : I → ℕ) (i : I) : start d i + d i ≤ ∑ j, d j :=
  start_le d i (fun _ _ ↦ mem_univ _)

theorem start_sep (d : I → ℕ) {i j : I} (h : i < j) : start d i + d i ≤ start d j :=
  start_le d i (fun _ hx ↦ mem_filter.mpr ⟨mem_univ _,hx.trans_lt h⟩)

/-- The right endpoints determine every interval length. -/
theorem ends_injective {d d' : I → ℕ}
    (h : ∀ i, start d i + d i = start d' i + d' i) : d = d' := by
  by_contra hn
  have hne : (univ.filter (fun i ↦ d i ≠ d' i)).Nonempty := by
    by_contra hb
    apply hn
    funext i
    by_contra hi
    exact hb ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image _ id hne
  have hs : start d i = start d' i := by
    apply sum_congr rfl
    intro j hj
    by_contra bad
    exact (not_le_of_gt (mem_filter.mp hj).2)
      (hmin j (mem_filter.mpr ⟨mem_univ _,bad⟩))
  have he := h i
  rw [hs] at he
  exact (mem_filter.mp hi).2 (Nat.add_left_cancel he)

abbrev Site (d : I → ℕ) (u : ℕ) := (Σ i, Fin (d i)) ⊕ Fin u

variable {d : I → ℕ} {u : ℕ}

def address (d : I → ℕ) (u : ℕ) : Site d u → ℕ
  | .inl ⟨i,j⟩ => start d i + j.val
  | .inr j => (∑ i, d i) + j.val

def pack (z : I → ℕ) (l : ∀ i, Fin (d i) → ℕ) (r : Fin u → ℕ) : Site d u → ℕ
  | .inl ⟨i,j⟩ => start z i + l i j
  | .inr j => (∑ i, z i) + r j

/-- Fixed linearization, depending only on the lengths of the rows. -/
theorem serial (d : I → ℕ) (u n : ℕ) (hn : (∑ i, d i)+u = n) :
    ∃ J : Fin n ≃ Site d u, Monotone (address d u ∘ J) := by
  have hc : Fintype.card (Site d u) = n := by
    simpa only [Site,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] using hn
  let base : Fin n ≃ Site d u := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨(Tuple.sort (address d u ∘ base)).trans base, Tuple.monotone_sort (address d u ∘ base)⟩

theorem pack_mono (z : I → ℕ) (l : ∀ i, Fin (d i) → ℕ) (r : Fin u → ℕ)
    (hl : ∀ i, Monotone (l i)) (hz : ∀ i j, l i j ≤ z i) (hr : Monotone r)
    {a b : Site d u} (h : address d u a ≤ address d u b) :
    pack z l r a ≤ pack z l r b := by
  rcases a with ⟨i,j⟩ | j <;> rcases b with ⟨i',j'⟩ | j' <;>
    simp only [address,pack] at h ⊢
  · rcases lt_trichotomy i i' with hi|hi|hi
    · exact (Nat.add_le_add_left (hz i j) _).trans
        ((start_sep z hi).trans (Nat.le_add_right _ _))
    · subst i'
      exact Nat.add_le_add_left (hl i (show j ≤ j' from Nat.le_of_add_le_add_left h)) _
    · have h₁ := start_sep d hi
      have h₂ := j'.isLt
      omega
  · exact (Nat.add_le_add_left (hz i j) _).trans
      ((start_total z i).trans (Nat.le_add_right _ _))
  · have h₁ := start_total d i'
    have h₂ := j'.isLt
    omega
  · exact Nat.add_le_add_left (hr (show j ≤ j' from Nat.le_of_add_le_add_left h)) _

theorem pack_bounded (z : I → ℕ) (l : ∀ i, Fin (d i) → ℕ) (r : Fin u → ℕ)
    {K : ℕ} (hz : ∀ i j, l i j ≤ z i) (hs : (∑ i, z i) ≤ K)
    (hr : ∀ j, (∑ i, z i) + r j ≤ K) : ∀ a, pack z l r a ≤ K := by
  rintro (⟨i,j⟩ | j)
  · exact (Nat.add_le_add_left (hz i j) _).trans ((start_total z i).trans hs)
  · exact hr j

theorem pack_recover {z z' : I → ℕ} {l l' : ∀ i, Fin (d i) → ℕ} {r r' : Fin u → ℕ}
    (peak : ∀ i, Fin (d i)) (hl : ∀ i, l i (peak i) = z i)
    (hl' : ∀ i, l' i (peak i) = z' i) (h : pack z l r = pack z' l' r') :
    z = z' ∧ l = l' ∧ r = r' := by
  have he : z = z' := by
    apply ends_injective
    intro i
    simpa only [pack,hl,hl'] using congrFun h (.inl ⟨i,peak i⟩)
  subst z'
  refine ⟨rfl,?_,?_⟩
  · funext i j
    exact Nat.add_left_cancel (show start z i + l i j = start z i + l' i j from
      congrFun h (.inl ⟨i,j⟩))
  · funext j
    exact Nat.add_left_cancel (show (∑ i, z i) + r j = (∑ i, z i) + r' j from
      congrFun h (.inr j))

#print axioms pack_recover
end
end KiwiLean.P6b.Chamber
