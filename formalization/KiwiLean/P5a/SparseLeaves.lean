module

public import KiwiLean.P5a.SparseGridGeometry

/-! Sparse leaves listed once in spatial order. -/
@[expose] public section
namespace KiwiLean.P5a.SparseGrid

open ClockGrid Finset

abbrev Leaf := Σ j : ℕ, ClockNode j

def lo (r : ℤ) (d : ℕ) (a : Leaf) := left r d a.2
def hi (r : ℤ) (d : ℕ) (a : Leaf) := lo r d a + width d a.1

variable {m d i j : ℕ} {r : ℤ} {S : Finset (ClockNode m)} {a b : Leaf}

theorem lo_lt_hi (r : ℤ) (d : ℕ) (a : Leaf) : lo r d a < hi r d a := by
  unfold hi
  exact lt_add_of_pos_right _ (Nat.cast_pos.mpr (width_pos _ _))

/-- The comparison is on the actual spatial left endpoints, independently
of the order in which the different depths were collected. -/
noncomputable def enumerate (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ) : List Leaf :=
  ((range (m+1)).sigma (leaves S)).toList.mergeSort
    (fun a b => decide (lo r d a ≤ lo r d b))

@[simp] theorem mem_enumerate : a ∈ enumerate S r d ↔ a.2 ∈ leaves S a.1 := by
  rw [enumerate, List.mem_mergeSort, mem_toList, mem_sigma, mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (node_depth (mem_leaves.mp h).1), h⟩⟩

theorem selected_mem {p : ClockNode m} (hp : p ∈ S) : (⟨m, p⟩ : Leaf) ∈ enumerate S r d :=
  mem_enumerate.mpr (selected_leaf hp)

theorem enumerate_nodup (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ) :
    (enumerate S r d).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList _)

theorem enumerate_length (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ) :
    (enumerate S r d).length = ∑ i ∈ range (m+1), (leaves S i).card := by
  rw [enumerate, List.length_mergeSort, length_toList, card_sigma]

theorem enumerate_lower (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ) :
    S.card ≤ (enumerate S r d).length := by
  rw [enumerate_length]
  exact (card_le_card (show S ⊆ leaves S m from fun _ h => selected_leaf h)).trans
    (single_le_sum (f := fun i => (leaves S i).card) (fun i _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self m)))

theorem enumerate_upper (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ) :
    (enumerate S r d).length ≤ ∑ i ∈ range (m+1), (nodes S i).card := by
  rw [enumerate_length]
  exact sum_le_sum fun _ _ => card_le_card fun _ h => (mem_leaves.mp h).1

theorem enumerate_pos (hS : S.Nonempty) : 0 < (enumerate S r d).length :=
  (card_pos.mpr hS).trans_le (enumerate_lower S r d)

theorem enumerate_depth (ha : a ∈ enumerate S r d) : a.1 ≤ m :=
  node_depth (mem_leaves.mp (mem_enumerate.mp ha)).1

theorem enumerate_endpoints (hd : m ≤ d) (ha : a ∈ enumerate S r d) :
    r ≤ lo r d a ∧ hi r d a ≤ r + (↑(2^d : ℕ) : ℤ) := by
  have hs := block_subset (r := r) ((enumerate_depth ha).trans hd) a.2
  have hp := lo_lt_hi r d a
  have h₁ := mem_Ico.mp (hs (show lo r d a ∈ block r d a.2 from mem_Ico.mpr ⟨le_rfl, hp⟩))
  have h₂ := mem_Ico.mp (hs (show hi r d a - 1 ∈ block r d a.2 from
    mem_Ico.mpr ⟨by change lo r d a ≤ _; omega, by change _ < hi r d a; omega⟩))
  exact ⟨h₁.1, by omega⟩

theorem enumerate_disjoint (hd : m ≤ d) (ha : a ∈ enumerate S r d) (hb : b ∈ enumerate S r d)
    (hne : a ≠ b) : Disjoint (block r d a.2) (block r d b.2) := by
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := b
  by_cases he : i = j
  · subst j
    exact block_disjoint ((enumerate_depth ha).trans hd)
      (show p ≠ q from fun heq => hne (by rw [heq]))
  · exact leaves_disjoint hd (mem_enumerate.mp ha) (mem_enumerate.mp hb) he

/-- In spatial order each block ends at or before the next block starts. -/
theorem enumerate_separated (hd : m ≤ d) :
    (enumerate S r d).Pairwise (fun a b => hi r d a ≤ lo r d b) := by
  have hsorted : (enumerate S r d).Pairwise (fun a b => lo r d a ≤ lo r d b) := by
    have h := List.pairwise_mergeSort (le := fun a b => decide (lo r d a ≤ lo r d b))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _)
      ((range (m+1)).sigma (leaves S)).toList
    simpa only [decide_eq_true_eq, enumerate] using h
  apply (hsorted.and (List.nodup_iff_pairwise_ne.mp (enumerate_nodup S r d))).imp_of_mem
  intro a b ha hb h
  exact le_of_not_gt fun hlt => disjoint_left.mp (enumerate_disjoint hd ha hb h.2)
    (mem_Ico.mpr ⟨h.1, hlt⟩) (mem_Ico.mpr ⟨le_rfl, lo_lt_hi r d b⟩)

theorem enumerate_strict (hd : m ≤ d) :
    (enumerate S r d).Pairwise (fun a b => lo r d a < lo r d b) :=
  (enumerate_separated hd).imp fun he => (lo_lt_hi _ _ _).trans_le he

theorem enumerate_cover (S : Finset (ClockNode m)) (hd : m ≤ d) {x : ℤ}
    (hx : x ∈ Ico r (r + (↑(2^d : ℕ) : ℤ))) :
    ∃ j : ℕ, ∃ hj : j < (enumerate S r d).length,
      lo r d (enumerate S r d)[j] ≤ x ∧ x < hi r d (enumerate S r d)[j] := by
  obtain ⟨i, _, p, hp, hx'⟩ := leaves_cover S hd hx
  have ha : (⟨i,p⟩ : Leaf) ∈ enumerate S r d := mem_enumerate.mpr hp
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem ha
  exact ⟨j, hj, by rw [he]; exact mem_Ico.mp hx'⟩

theorem first_lo (hd : m ≤ d) (hlen : 0 < (enumerate S r d).length) :
    lo r d (enumerate S r d)[0] = r := by
  obtain ⟨j, hj, h₁, _⟩ := enumerate_cover S hd
    (show r ∈ Ico r (r + (↑(2^d : ℕ) : ℤ)) from mem_Ico.mpr ⟨le_rfl, by simp⟩)
  apply le_antisymm _ (enumerate_endpoints hd (List.getElem_mem hlen)).1
  cases j with
  | zero => exact h₁
  | succ j =>
    exact (List.pairwise_iff_getElem.mp (enumerate_strict hd) _ _ hlen hj
      (Nat.succ_pos j)).le.trans h₁

private theorem exists_after (hd : m ≤ d) (hi' : i < (enumerate S r d).length)
    (he : hi r d (enumerate S r d)[i] < r + (↑(2^d : ℕ) : ℤ)) :
    ∃ j : ℕ, ∃ hj : j < (enumerate S r d).length,
      i < j ∧ lo r d (enumerate S r d)[j] ≤ hi r d (enumerate S r d)[i] := by
  have hl := (enumerate_endpoints hd (List.getElem_mem hi')).1
  obtain ⟨j, hj, h₁, h₂⟩ := enumerate_cover S hd
    (mem_Ico.mpr ⟨hl.trans (lo_lt_hi _ _ _).le, he⟩)
  refine ⟨j, hj, ?_, h₁⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact h
  · exact False.elim (lt_irrefl _ h₂)
  · have he' := List.pairwise_iff_getElem.mp (enumerate_separated hd) _ _ hj hi' h
    exact False.elim ((he'.trans_lt (lo_lt_hi _ _ _)).not_ge h₂.le)

theorem last_hi (hd : m ≤ d) (hi' : i < (enumerate S r d).length)
    (he : i+1 = (enumerate S r d).length) :
    hi r d (enumerate S r d)[i] = r + (↑(2^d : ℕ) : ℤ) := by
  refine ((enumerate_endpoints hd (List.getElem_mem hi')).2).eq_of_not_lt ?_
  intro h
  obtain ⟨j, hj, hij, _⟩ := exists_after hd hi' h
  omega

theorem next_eq (hd : m ≤ d) (hi' : i+1 < (enumerate S r d).length) :
    hi r d (enumerate S r d)[i] = lo r d (enumerate S r d)[i+1] := by
  have h₁ := List.pairwise_iff_getElem.mp (enumerate_separated hd) i (i+1)
    (by omega) hi' (Nat.lt_succ_self i)
  have h₂ := (lo_lt_hi r d _).trans_le (enumerate_endpoints hd (List.getElem_mem hi')).2
  obtain ⟨j, hj, hij, he⟩ := exists_after hd (show i < _ by omega) (h₁.trans_lt h₂)
  apply le_antisymm h₁
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | h
  · exact he
  · exact (List.pairwise_iff_getElem.mp (enumerate_strict hd) _ _ hi' hj h).le.trans he

theorem next_widths (hd : m ≤ d) (hi' : i+1 < (enumerate S r d).length) :
    width d (enumerate S r d)[i].1 ≤ 2 * width d (enumerate S r d)[i+1].1 ∧
    width d (enumerate S r d)[i+1].1 ≤ 2 * width d (enumerate S r d)[i].1 :=
  adjacent_widths hd (mem_enumerate.mp (List.getElem_mem (by omega : i < (enumerate S r d).length)))
    (mem_enumerate.mp (List.getElem_mem hi')) (next_eq hd hi')

end KiwiLean.P5a.SparseGrid
