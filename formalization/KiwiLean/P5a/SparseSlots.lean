module

public import KiwiLean.P5a.SparseLeavesTime
public import KiwiLean.P5a.SparseWindow

/-! # A fixed array of candidate comparisons for all sparse frontiers

The center of a slot is a level-j boundary x. A preceding leaf has one
of three possible depths, and both leaves can have either orientation
inside their parents. This gives twelve slots per boundary, independent
of both the selected set and the path. Every active comparison uses
two blocks of width at least b in a common window of width 8b. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Finset ClockGrid SparseGrid

set_option maxHeartbeats 1000000

variable {m d i j : ℕ} {r : ℤ} {S : Finset (ClockNode m)}

def center (r : ℤ) (d j k : ℕ) : ℤ := r + (k/12 : ℕ) * (width d j : ℤ)

def windowLeft (r : ℤ) (d j k : ℕ) : ℤ :=
  max r (min (center r d j k - 4 * (width d j : ℤ))
    (r + (↑(2^d : ℕ) : ℤ) - 8 * (width d j : ℤ)))

def window (r : ℤ) (d j k : ℕ) : Finset ℤ :=
  Ico (windowLeft r d j k) (windowLeft r d j k + (↑(8 * width d j : ℕ) : ℤ))

theorem windowLeft_mono (r : ℤ) (d j : ℕ) : Monotone (windowLeft r d j) := by
  intro i k hik
  have hh : i/12 ≤ k/12 := Nat.div_le_div_right hik
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℤ) |>.mpr hh)
    (Nat.cast_nonneg (α := ℤ) (width d j))
  unfold windowLeft center
  omega

theorem window_bounds (hj : 3 ≤ j) (hd : j ≤ d) (r : ℤ) (k : ℕ) :
    r ≤ windowLeft r d j k ∧
    windowLeft r d j k + (↑(8 * width d j : ℕ) : ℤ) ≤ r + (↑(2^d : ℕ) : ℤ) := by
  have h₀ : 8 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have h₁ := (Nat.mul_le_mul_right (width d j) h₀).trans_eq (width_mul hd)
  unfold windowLeft
  omega

theorem window_card (r : ℤ) (d j k : ℕ) : (window r d j k).card = 8 * width d j := by
  simp [window, Int.card_Ico]
  omega

private theorem window_contains {k : ℕ} {x : ℤ}
    (hx : x ∈ Ico r (r + (↑(2^d : ℕ) : ℤ)))
    (hl : center r d j k - 4 * (width d j : ℤ) ≤ x)
    (hu : x < center r d j k + 4 * (width d j : ℤ)) :
    x ∈ window r d j k := by
  rw [mem_Ico] at hx
  rw [window,mem_Ico,windowLeft]
  omega

/-- Impossible configurations are harmless: replace their spatial
blocks by the encompassing window. -/
def safe (r : ℤ) (d j k : ℕ) (B : Finset ℤ) : Finset ℤ :=
  if B ⊆ window r d j k ∧ width d j ≤ B.card then B else window r d j k

theorem safe_spec (r : ℤ) (d j k : ℕ) (B : Finset ℤ) :
    safe r d j k B ⊆ window r d j k ∧ width d j ≤ (safe r d j k B).card := by
  unfold safe
  split
  · assumption
  · exact ⟨Subset.rfl,by rw [window_card]; omega⟩

def candidate (r : ℤ) (d j k : ℕ) : Finset ℤ :=
  let w := (width d j : ℤ)
  let a := center r d j k - (if k%2 = 1 then w else 0)
  safe r d j k (Ico a (a + 2*w))

def predecessor (r : ℤ) (d j k : ℕ) : Finset ℤ :=
  let w := (width d (j-1 + (k%12)/4) : ℤ)
  let a := center r d j k - w - (if (k/2)%2 = 1 then w else 0)
  safe r d j k (Ico a (a + 2*w))

theorem candidate_spec (r : ℤ) (d j k : ℕ) :
    candidate r d j k ⊆ window r d j k ∧ width d j ≤ (candidate r d j k).card :=
  safe_spec _ _ _ _ _

theorem predecessor_spec (r : ℤ) (d j k : ℕ) :
    predecessor r d j k ⊆ window r d j k ∧ width d j ≤ (predecessor r d j k).card :=
  safe_spec _ _ _ _ _

private theorem parent_shape {l : ℕ} (hl : l+1 ≤ d) (p : ClockNode (l+1)) :
    let w := (width d (l+1) : ℤ)
    let a := left r d p - (if (p 0).toNat = 1 then w else 0)
    block r d (clockParent p) = Ico a (a + 2*w) := by
  intro w a
  have he : a = left r d (clockParent p) := by
    unfold a w
    rw [left.eq_2]
    cases p 0 <;> simp
  rw [block, he, width_split hl, Nat.cast_mul, Nat.cast_ofNat]

private theorem parent_safe {l k : ℕ} (hl : l+1 ≤ d) (p : ClockNode (l+1))
    (hx : left r d p ≤ center r d j k ∧ center r d j k ≤ left r d p + width d (l+1))
    (hw : width d j ≤ 2 * width d (l+1) ∧ width d (l+1) ≤ 2 * width d j) :
    safe r d j k (block r d (clockParent p)) = block r d (clockParent p) := by
  unfold safe
  apply ite_eq_left
  refine ⟨?_,by rw [card_block, width_split hl]; exact hw.1⟩
  intro x h
  have hsub := block_subset (r := r) (show l ≤ d by omega) (clockParent p) h
  rw [block,mem_Ico,width_split hl] at h
  rw [left.eq_2] at hx
  apply window_contains hsub <;> split at hx <;> omega

/-- The nonzero skip of a leaf is represented by a fixed spatial slot.
The interval of twelve allowed slot indices gives strict order across
distinct centers, without coding any choice of spatial configuration. -/
theorem slot_exists (hd : m ≤ d) (hj : 3 ≤ j) (hi : i+1 < (enumerate S r d).length)
    (he : (label S r d (i+1)).1 = j) :
    let P := label S r d (i+1)
    let Q := label S r d i
    ∃ k : ℕ, k/12 = index P.2 ∧
      candidate r d j k = block r d (leafParent P).2 ∧
      predecessor r d j k = block r d (leafParent Q).2 := by
  intro P Q
  have hi' : i < (enumerate S r d).length := by omega
  have hp : P.2 ∈ leaves S P.1 := label_mem hi
  have hq : Q.2 ∈ leaves S Q.1 := label_mem hi'
  have heq : left r d Q.2 + width d Q.1 = left r d P.2 := by
    change SparseGrid.hi r d (label S r d i) = lo r d (label S r d (i+1))
    rw [label_eq hi',label_eq hi]
    exact next_eq hd hi
  have ht : Touch r d Q.2 P.2 := ⟨by omega,heq.ge⟩
  have h₁ := touching_depths hd hp hq ht.symm
  have h₂ := touching_depths hd hq hp ht
  have hw := adjacent_widths hd hq hp heq
  have hp' := (node_depth (mem_leaves.mp hp).1).trans hd
  have hq' := (node_depth (mem_leaves.mp hq).1).trans hd
  change P.1 = j at he
  clear_value P
  clear_value Q
  obtain ⟨l,p⟩ := P
  obtain ⟨s,q⟩ := Q
  change l = j at he
  subst j
  change s ≤ l+1 at h₁
  change l ≤ s+1 at h₂
  cases l with
  | zero => omega
  | succ l =>
    cases s with
    | zero => omega
    | succ s =>
      change l+1 ≤ d at hp'
      change s+1 ≤ d at hq'
      change left r d q + width d (s+1) = left r d p at heq
      let k := 12 * index p + 4 * (s+1-l) + 2 * (q 0).toNat + (p 0).toNat
      have ha : (p 0).toNat ≤ 1 := by cases p 0 <;> decide
      have hb : (q 0).toNat ≤ 1 := by cases q 0 <;> decide
      have hk : k/12 = index p := by unfold k; omega
      have hk₁ : k%2 = (p 0).toNat := by unfold k; omega
      have hk₂ : (k/2)%2 = (q 0).toNat := by unfold k; omega
      have hk₃ : l+1-1 + (k%12)/4 = s+1 := by unfold k; omega
      have hx : center r d (l+1) k = left r d p := by
        rw [center,hk,left_eq r hp']
      refine ⟨k,hk,?_,?_⟩
      · change candidate r d (l+1) k = block r d (clockParent p)
        unfold candidate
        simp only [hx,hk₁]
        rw [← parent_shape (r := r) hp' p]
        exact parent_safe hp' p (by rw [hx]; omega) (by omega)
      · change predecessor r d (l+1) k = block r d (clockParent q)
        unfold predecessor
        simp only [hk₃,hx,hk₂,← heq,add_sub_cancel_right]
        rw [← parent_shape (r := r) hq' q]
        exact parent_safe hq' q (by rw [hx]; omega) ⟨hw.2,hw.1⟩

end KiwiLean.P5a.SparseReplay
