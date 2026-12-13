module

public import KiwiLean.P5a.UpperTree
public import KiwiLean.P5a.Occupation

/-! Dyadic spatial intervals and their preimages under a monotone schedule. -/
@[expose] public section
namespace KiwiLean.P5a.ClockGrid

open Finset

/-- Number of unit cells in a node at level `m`. -/
def width (d m : ℕ) : ℕ := 2^(d-m)

/-- The latest bit is stored first. A true bit selects the right half. -/
def left (r : ℤ) (d : ℕ) : {m : ℕ} → ClockNode m → ℤ
  | 0, _ => r
  | m+1, p => left r d (clockParent p) + if p 0 then (width d (m+1) : ℤ) else 0

def block (r : ℤ) (d : ℕ) {m : ℕ} (p : ClockNode m) : Finset ℤ :=
  Ico (left r d p) (left r d p + width d m)

def times (z : ℕ → ℤ) (n : ℕ) (B : Finset ℤ) : Finset ℕ :=
  (range n).filter (fun t => z t ∈ B)

variable {r : ℤ} {d m n t v : ℕ} {p q : ClockNode m} {z : ℕ → ℤ} {B : Finset ℤ}

theorem width_pos (d m : ℕ) : 0 < width d m := by unfold width; positivity

@[simp] theorem width_zero (d : ℕ) : width d 0 = 2^d := by simp [width]

@[simp] theorem width_last (d : ℕ) : width d d = 1 := by simp [width]

theorem width_split (hm : m < d) : width d m = 2 * width d (m+1) := by
  unfold width
  rw [show d - m = d - (m+1) + 1 by omega, pow_succ']

theorem width_mul (hm : m ≤ d) : 2^m * width d m = 2^d := by
  rw [width, ← pow_add, Nat.add_sub_of_le hm]

@[simp] theorem left_false (r : ℤ) (d : ℕ) (p : ClockNode m) :
    left r d (clockChild p false) = left r d p := by
  rw [left, clockParent_child]
  simp [clockChild, Fin.consEquiv]

@[simp] theorem left_true (r : ℤ) (d : ℕ) (p : ClockNode m) :
    left r d (clockChild p true) = left r d p + width d (m+1) := by
  rw [left, clockParent_child]
  simp [clockChild, Fin.consEquiv]

theorem child_parent (p : ClockNode (m+1)) : clockChild (clockParent p) (p 0) = p := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [clockChild, clockParent, Fin.consEquiv]

@[simp] theorem card_block (r : ℤ) (d : ℕ) (p : ClockNode m) :
    (block r d p).card = width d m := by
  simp [block, Int.card_Ico]

theorem block_nonempty (r : ℤ) (d : ℕ) (p : ClockNode m) : (block r d p).Nonempty :=
  card_pos.mp ((card_block r d p).symm ▸ width_pos d m)

theorem block_root (r : ℤ) (d : ℕ) (p : ClockNode 0) :
    block r d p = Ico r (r + (↑(2^d : ℕ) : ℤ)) := by
  rw [block, left, width_zero]

theorem block_leaf (r : ℤ) (d : ℕ) (p : ClockNode d) : block r d p = {left r d p} := by
  ext j
  simp only [block, mem_Ico, width_last, Nat.cast_one, mem_singleton]
  omega

theorem block_split (hm : m < d) (p : ClockNode m) :
    block r d p = block r d (clockChild p false) ∪ block r d (clockChild p true) := by
  ext j
  simp only [block, mem_union, mem_Ico, left_false, left_true]
  have := width_split hm
  omega

theorem children_disjoint (r : ℤ) (d : ℕ) (p : ClockNode m) :
    Disjoint (block r d (clockChild p false)) (block r d (clockChild p true)) := by
  apply disjoint_left.mpr
  intro a ha hb
  simp only [block, mem_Ico, left_false, left_true] at ha hb
  exact ha.2.not_ge hb.1

theorem child_subset (hm : m < d) (p : ClockNode m) (b : Bool) :
    block r d (clockChild p b) ⊆ block r d p := by
  rw [block_split hm p]
  cases b
  · exact subset_union_left
  · exact subset_union_right

theorem parent_subset (hm : m < d) (p : ClockNode (m+1)) :
    block r d p ⊆ block r d (clockParent p) := by
  simpa only [child_parent] using child_subset (r := r) hm (clockParent p) (p 0)

theorem block_subset (hm : m ≤ d) (p : ClockNode m) :
    block r d p ⊆ Ico r (r + (↑(2^d : ℕ) : ℤ)) := by
  induction m with
  | zero => exact (block_root r d p).subset
  | succ m ih => exact (parent_subset hm p).trans (ih (by omega) _)

theorem block_disjoint (hm : m ≤ d) (hpq : p ≠ q) :
    Disjoint (block r d p) (block r d q) := by
  induction m with
  | zero => exact False.elim (hpq (Subsingleton.elim _ _))
  | succ m ih =>
    by_cases he : clockParent p = clockParent q
    · have hb : p 0 ≠ q 0 := by
        intro h
        exact hpq ((child_parent p).symm.trans (by rw [he, h, child_parent]))
      have hd : Disjoint (block r d (clockChild (clockParent p) (p 0)))
          (block r d (clockChild (clockParent q) (q 0))) := by
        rw [he]
        cases hp : p 0 <;> cases hq : q 0
        · exact False.elim (hb (hp.trans hq.symm))
        · exact children_disjoint _ _ _
        · exact (children_disjoint _ _ _).symm
        · exact False.elim (hb (hp.trans hq.symm))
      simpa only [child_parent] using hd
    · exact (ih (by omega) he).mono (parent_subset hm p) (parent_subset hm q)

theorem block_separated (hm : m ≤ d) (hpq : p ≠ q) :
    left r d p + width d m ≤ left r d q ∨ left r d q + width d m ≤ left r d p := by
  have hd := disjoint_left.mp (block_disjoint (r := r) hm hpq)
  have h₁ := @hd (left r d p)
  have h₂ := @hd (left r d q)
  simp only [block, mem_Ico] at h₁ h₂
  have := width_pos d m
  omega

theorem mem_level (hm : m ≤ d) {a : ℤ} (ha : a ∈ Ico r (r + (↑(2^d : ℕ) : ℤ))) :
    ∃ p : ClockNode m, a ∈ block r d p := by
  induction m with
  | zero => exact ⟨fun _ => false, by rw [block_root]; exact ha⟩
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    rw [block_split hm p, mem_union] at hp
    exact hp.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)

@[simp] theorem mem_times : t ∈ times z n B ↔ t < n ∧ z t ∈ B := by
  simp [times]

theorem times_subset (z : ℕ → ℤ) (n : ℕ) (B : Finset ℤ) : times z n B ⊆ range n :=
  filter_subset _ _

theorem times_root (hz : IsSchedule r (2^d) z) (p : ClockNode 0) :
    times z n (block r d p) = range n := by
  rw [block_root]
  exact filter_true_of_mem fun t _ => hz.2 t

theorem times_split (z : ℕ → ℤ) (n : ℕ) (hm : m < d) (p : ClockNode m) :
    times z n (block r d p) = times z n (block r d (clockChild p false)) ∪
      times z n (block r d (clockChild p true)) := by
  ext t
  rw [mem_union, mem_times, mem_times, mem_times, block_split hm p, mem_union, and_or_left]

theorem times_disjoint (z : ℕ → ℤ) (n : ℕ) (hm : m ≤ d) (hpq : p ≠ q) :
    Disjoint (times z n (block r d p)) (times z n (block r d q)) := by
  exact disjoint_left.mpr fun _ ht hv => disjoint_left.mp (block_disjoint hm hpq)
    (mem_times.mp ht).2 (mem_times.mp hv).2

theorem times_children_disjoint (z : ℕ → ℤ) (n : ℕ) (r : ℤ) (d : ℕ) (p : ClockNode m) :
    Disjoint (times z n (block r d (clockChild p false)))
      (times z n (block r d (clockChild p true))) :=
  disjoint_left.mpr fun _ ht hv => disjoint_left.mp (children_disjoint r d p)
    (mem_times.mp ht).2 (mem_times.mp hv).2

theorem times_cover (hz : IsSchedule r (2^d) z) (hm : m ≤ d) :
    univ.biUnion (fun p : ClockNode m => times z n (block r d p)) = range n := by
  ext t
  simp only [mem_biUnion, mem_univ, true_and, mem_times, mem_range]
  constructor
  · rintro ⟨_, ht, _⟩
    exact ht
  · intro ht
    obtain ⟨p, hp⟩ := mem_level hm (hz.2 t)
    exact ⟨p, ht, hp⟩

theorem times_ordered (hz : Monotone z) (hm : m ≤ d)
    (ht : t ∈ times z n (block r d p)) (hv : v ∈ times z n (block r d q)) (htv : t ≤ v) :
    p = q ∨ ∀ a ∈ block r d p, ∀ b ∈ block r d q, a ≤ b := by
  by_cases h : p = q
  · exact .inl h
  right
  intro a ha b hb
  have he := block_separated (r := r) hm h
  have hz' := hz htv
  simp only [mem_times, block, mem_Ico] at ht hv ha hb
  omega

/-- The schedule visits a spatial interval on one contiguous time interval,
possibly empty. -/
theorem times_ico (hz : Monotone z) (n : ℕ) (r : ℤ) (d : ℕ) (p : ClockNode m) :
    ∃ i j, i ≤ j ∧ j ≤ n ∧ times z n (block r d p) = Ico i j := by
  let T := times z n (block r d p)
  rcases T.eq_empty_or_nonempty with h | h
  · exact ⟨0, 0, le_rfl, Nat.zero_le _, by rw [Ico_self]; exact h⟩
  have ha := mem_times.mp (T.min'_mem h)
  have hb := mem_times.mp (T.max'_mem h)
  refine ⟨T.min' h, T.max' h + 1, (T.min'_le _ (T.max'_mem h)).trans (Nat.le_succ _),
    hb.1, ?_⟩
  ext i
  constructor
  · intro hi
    exact mem_Ico.mpr ⟨T.min'_le _ hi, Nat.lt_succ_of_le (T.le_max' _ hi)⟩
  · intro hi
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hi
    have hhi' := Nat.le_of_lt_succ hhi
    exact mem_times.mpr ⟨hhi'.trans_lt hb.1, mem_Ico.mpr
      ⟨(mem_Ico.mp ha.2).1.trans (hz hlo), (hz hhi').trans_lt (mem_Ico.mp hb.2).2⟩⟩

/-- The left half is visited before the right half, even when either
of the time intervals is empty. -/
theorem times_children_lt (hz : Monotone z)
    (ht : t ∈ times z n (block r d (clockChild p false)))
    (hv : v ∈ times z n (block r d (clockChild p true))) : t < v := by
  simp only [mem_times, block, mem_Ico, left_false, left_true] at ht hv
  exact lt_of_not_ge fun h => (ht.2.2.trans_le hv.2.1).not_ge (hz h)

/-- Equal cardinalities make the parent trapezoidal clock exactly the
average of the two child clocks. -/
theorem blockClock_split (K : ℝ → ℝ) (x : ℝ) (hm : m < d) (p : ClockNode m) :
    blockClock K (block r d p) x =
      (blockClock K (block r d (clockChild p false)) x +
        blockClock K (block r d (clockChild p true)) x) / 2 := by
  simp only [blockClock, expect_eq_sum_div_card, card_block]
  rw [block_split hm p, sum_union (children_disjoint r d p), width_split hm,
    Nat.cast_mul, Nat.cast_ofNat, ← add_div, div_div, mul_comm (2 : ℝ)]

theorem child_blockClock_le {K : ℝ → ℝ} (hK : ∀ x, 0 ≤ K x)
    (x : ℝ) (hm : m < d) (p : ClockNode m) (b : Bool) :
    blockClock K (block r d (clockChild p b)) x ≤ 2 * blockClock K (block r d p) x := by
  rw [blockClock_split K x hm p]
  have hn (c : Bool) := blockClock_nonneg hK (block r d (clockChild p c)) x
  cases b <;> linarith only [hn true, hn false]

theorem parent_blockClock_le {K : ℝ → ℝ} (hK : ∀ x, 0 ≤ K x)
    (x : ℝ) (hm : m < d) (p : ClockNode (m+1)) :
    blockClock K (block r d p) x ≤ 2 * blockClock K (block r d (clockParent p)) x := by
  simpa only [child_parent] using child_blockClock_le (r := r) hK x hm (clockParent p) (p 0)

end KiwiLean.P5a.ClockGrid
