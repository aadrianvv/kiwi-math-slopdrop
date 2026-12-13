module

public import KiwiLean.P5a.SparseGrid

/-! Coverage, uniqueness and local width control for the sparse leaves. -/
@[expose] public section
namespace KiwiLean.P5a.SparseGrid

open ClockGrid Finset

variable {i j m d : ℕ} {r : ℤ} {S : Finset (ClockNode m)}
    {p : ClockNode i} {q : ClockNode j}

/-- Where the closures of two spatial blocks meet. -/
def Touch (r : ℤ) (d : ℕ) (p : ClockNode i) (q : ClockNode j) : Prop :=
  left r d p ≤ left r d q + width d j ∧ left r d q ≤ left r d p + width d i

theorem Touch.symm (h : Touch r d p q) : Touch r d q p := ⟨h.2,h.1⟩

theorem Touch.parent {q : ClockNode (j+1)} (hj : j < d) (h : Touch r d p q) :
    Touch r d p (clockParent q) := by
  unfold Touch at *
  rw [left.eq_2] at h
  rw [width_split hj]
  cases hb : q 0 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h <;> omega

/-- A refined node forces all coarser blocks meeting its closure to split.
For consecutive scales this uses the one-neighbor buffer. -/
theorem split_touch (hd : m ≤ d) (hij : i < j) (hq : split S q)
    (ht : Touch r d p q) : split S p := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj := hq.1
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with he | hlt
    · subst j
      obtain ⟨_, t, hsel, h₁, h₂⟩ := hq
      have hw := width_pos d (i+1)
      have he₁ : 2 * index p ≤ index q + 1 := by
        apply Nat.le_of_mul_le_mul_right _ hw
        have hx := ht.1
        rw [left_eq _ (by omega : i ≤ d), left_eq _ (by omega : i+1 ≤ d),
          width_split (by omega : i < d)] at hx
        apply (Nat.cast_le (α := ℤ)).mp
        push_cast at hx ⊢
        linarith only [hx]
      have he₂ : index q ≤ 2 * (index p + 1) := by
        apply Nat.le_of_mul_le_mul_right _ hw
        have hx := ht.2
        rw [left_eq _ (by omega : i+1 ≤ d), left_eq _ (by omega : i ≤ d),
          width_split (by omega : i < d)] at hx
        apply (Nat.cast_le (α := ℤ)).mp
        push_cast at hx ⊢
        linarith only [hx]
      refine ⟨by omega, t, hsel, ?_⟩
      rw [ancestor_step (by omega : i < m)]
      omega
    · exact ih hlt (split_parent hq) (ht.parent (by omega))

theorem touching_depths (hd : m ≤ d) (hp : p ∈ leaves S i) (hq : q ∈ leaves S j)
    (ht : Touch r d p q) : j ≤ i + 1 := by
  cases j with
  | zero => omega
  | succ j =>
    have hj := node_depth (mem_leaves.mp hq).1
    by_contra! he
    exact (mem_leaves.mp hp).2 (split_touch hd (by omega : i < j)
      (mem_nodes.mp (mem_leaves.mp hq).1) (ht.parent (by omega)))

theorem width_le_double (hij : j ≤ i + 1) : width d i ≤ 2 * width d j := by
  unfold width
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- In spatial order a sparse leaf can be at most twice the width
of either of its two neighbors. -/
theorem adjacent_widths (hd : m ≤ d) (hp : p ∈ leaves S i) (hq : q ∈ leaves S j)
    (h : left r d p + width d i = left r d q) :
    width d i ≤ 2 * width d j ∧ width d j ≤ 2 * width d i := by
  have ht : Touch r d p q := ⟨by omega, h.ge⟩
  exact ⟨width_le_double (touching_depths hd hp hq ht),
    width_le_double (touching_depths hd hq hp ht.symm)⟩

private theorem split_of_overlap {a : ℤ} (hd : m ≤ d) (hij : i < j)
    (hq : q ∈ nodes S j) (hap : a ∈ block r d p) (haq : a ∈ block r d q) : split S p := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj := node_depth hq
    have ha := parent_subset (by omega : j < d) q haq
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with he | hlt
    · subst j
      have heq : p = clockParent q := by
        by_contra h
        exact disjoint_left.mp (block_disjoint (by omega : i ≤ d) h) hap ha
      rw [heq]
      exact mem_nodes.mp hq
    · exact ih hlt (parent_mem hq) ha

/-- Leaves at distinct levels cannot share any unit cell. At the same
level disjointness follows directly from `ClockGrid.block_disjoint`. -/
theorem leaves_disjoint (hd : m ≤ d) (hp : p ∈ leaves S i) (hq : q ∈ leaves S j)
    (hij : i ≠ j) : Disjoint (block r d p) (block r d q) := by
  refine disjoint_left.mpr fun a hap haq => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact (mem_leaves.mp hp).2 (split_of_overlap hd h (mem_leaves.mp hq).1 hap haq)
  · exact (mem_leaves.mp hq).2 (split_of_overlap hd h (mem_leaves.mp hp).1 haq hap)

/-- Descending via the unique child containing a cell terminates at a
leaf by depth `m`. The selection may be empty, in which case the root
itself is the leaf. -/
theorem leaves_cover (S : Finset (ClockNode m)) (hd : m ≤ d) {a : ℤ}
    (ha : a ∈ Ico r (r + (↑(2^d : ℕ) : ℤ))) :
    ∃ j ≤ m, ∃ q ∈ leaves S j, a ∈ block r d q := by
  by_contra h
  have hn : ∀ i ≤ m, ∃ p ∈ nodes S i, a ∈ block r d p := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨fun _ => false, root_mem _ _, by rw [block_root]; exact ha⟩
    | succ i ih =>
      intro hi
      obtain ⟨p, hp, hap⟩ := ih (by omega)
      have hs : split S p := by
        by_contra hs
        exact h ⟨i, by omega, p, mem_leaves.mpr ⟨hp, hs⟩, hap⟩
      rw [block_split (by omega : i < d) p, mem_union] at hap
      rcases hap with hl | hr
      · exact ⟨_, child_mem hs false, hl⟩
      · exact ⟨_, child_mem hs true, hr⟩
  obtain ⟨p, hp, hap⟩ := hn m le_rfl
  exact h ⟨m, le_rfl, p, mem_leaves.mpr ⟨hp, fun hs => (lt_irrefl m) hs.1⟩, hap⟩

end KiwiLean.P5a.SparseGrid
