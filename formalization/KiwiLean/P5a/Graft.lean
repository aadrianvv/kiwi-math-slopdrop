module

public import KiwiLean.P5a.GraftBasic
public import KiwiLean.P5a.AllocationBounds

/-! Grafting an array of ordered trees, row by row. Ranks are counted from
the end of the traversal, starting at one. The recursion reads as many
trees as the full forest requires, without a cutoff at twice the initial
number of roots. -/

@[expose] public section
namespace KiwiLean.P5a.Forest

open Finset
open Query (Grid)

/-- A contiguous block of trees in traversal order. Its ranks run from
`r+n` down to `r+1`. -/
def row (X : Grid → Tree) (i r n : ℕ) : List Tree :=
  (List.range n).reverse.map (fun j => X (i, r+j+1))

/-- Number of descendants in generation `a` for each tree of the array. -/
def counts (a : ℕ) (X : Grid → Tree) (p : Grid) : ℕ :=
  (generation a [X p]).length

/-- Starting in row `i` with `m` roots, use `k` rows, each supplying `a`
generations. Vertices on the bottom boundary are retained as leaves. -/
def stack (a : ℕ) (X : Grid → Tree) (i k m : ℕ) : List Tree :=
  match k with
  | 0 => List.replicate m (.node [])
  | k+1 =>
    let f := row X i 0 m
    graft a f (stack a X (i+1) k (generation a f).length)

variable (a : ℕ) (X : Grid → Tree) (i k m b c : ℕ)

@[simp] theorem row_length : (row X i b c).length = c := by simp [row]

theorem row_add : row X i 0 (b+c) = row X i b c ++ row X i 0 b := by
  simp [row, List.range_add, List.map_reverse, List.map_map, Function.comp_def]

theorem row_succ : row X i b (c+1) = X (i,b+c+1) :: row X i b c := by
  simp [row, List.range_succ, List.reverse_append]

theorem row_eq_ofFn : row X i b c =
    (List.ofFn (fun j : Fin c => X (i,b+j.val+1))).reverse := by
  induction c with
  | zero => simp [row]
  | succ c ih =>
    rw [row_succ, List.ofFn_succ', List.concat_eq_append, List.reverse_append, ih]
    rfl

theorem row_generation_length :
    (generation a (row X i 0 m)).length = ∑ j ∈ range m, counts a X (i,j+1) := by
  induction m with
  | zero => simp [row]
  | succ m ih =>
    rw [row_succ, Nat.zero_add, show X (i,m+1) :: row X i 0 m =
      [X (i,m+1)] ++ row X i 0 m from rfl, generation_append, List.length_append,
      ih, sum_range_succ, Nat.add_comm]
    rfl

@[simp] theorem stack_length : (stack a X i k m).length = m := by
  induction k generalizing i m with
  | zero => simp [stack]
  | succ k ih =>
    rw [stack, graft_length (ih _ _), row_length]

theorem generation_stack : generation a (stack a X i (k+1) m) =
    stack a X (i+1) k (generation a (row X i 0 m)).length := by
  rw [stack]
  exact generation_graft (stack_length _ _ _ _ _)

/-- Initial ranks of a row form a suffix of the fully grafted forest,
including all their future descendants. -/
theorem stack_suffix : stack a X i k b <:+ stack a X i k (b+c) := by
  induction k generalizing i b c with
  | zero =>
    rw [stack, stack, Nat.add_comm b c, List.replicate_add]
    exact ⟨_, rfl⟩
  | succ k ih =>
    rw [stack, stack, row_add, generation_append, List.length_append, Nat.add_comm
      (generation a (row X i b c)).length]
    obtain ⟨g, hg⟩ := ih (i+1) (generation a (row X i 0 b)).length
      (generation a (row X i b c)).length
    have hl : g.length = (generation a (row X i b c)).length := by
      have he := congrArg List.length hg
      rw [List.length_append, stack_length, stack_length] at he
      omega
    rw [← hg, graft_append hl]
    exact ⟨_, rfl⟩

/-- The `c` early trees contribute their original score up to depth `a`.
The suffix of `b` reserved trees continues in the following rows. -/
theorem score_stack_step :
    score a (row X i b c) +
      score (k*a) (stack a X (i+1) k (generation a (row X i 0 b)).length) ≤
    score ((k+1)*a) (stack a X i (k+1) (b+c)) := by
  obtain ⟨g, hg⟩ := stack_suffix a X (i+1) k (generation a (row X i 0 b)).length
    (generation a (row X i b c)).length
  have hl : g.length = (generation a (row X i b c)).length := by
    have he := congrArg List.length hg
    rw [List.length_append, stack_length, stack_length] at he
    omega
  rw [stack, row_add, generation_append, List.length_append,
    Nat.add_comm (generation a (row X i b c)).length, ← hg, graft_append hl,
    Nat.succ_mul, Nat.add_comm (k*a) a]
  have h := score_concat a (k*a) (graft a (row X i b c) g)
    (graft a (row X i 0 b) (stack a X (i+1) k (generation a (row X i 0 b)).length))
  rw [score_graft, generation_graft (stack_length _ _ _ _ _)] at h
  exact h

/-- The comparison is deterministic and works for any schedule satisfying
the count recursion. The reserves may depend on the entire array. -/
theorem score_stack (N r t : ℕ → ℕ)
    (hs : ∀ j < k, N (i+j) = r (i+j) + t (i+j))
    (hn : ∀ j < k, N (i+j+1) = (generation a (row X (i+j) 0 (r (i+j)))).length) :
    (∑ j ∈ range k, score a (row X (i+j) (r (i+j)) (t (i+j)))) ≤
      score (k*a) (stack a X i k (N i)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hs₀ := hs 0 (Nat.succ_pos k)
    have hn₀ := hn 0 (Nat.succ_pos k)
    simp only [Nat.add_zero] at hs₀ hn₀
    have hh := ih (i+1)
      (fun j hj => by rw [Nat.add_right_comm]; exact hs (j+1) (by omega))
      (fun j hj => by rw [Nat.add_right_comm i 1 j]; exact hn (j+1) (by omega))
    rw [hn₀] at hh
    rw [sum_range_succ', Nat.add_zero, Nat.add_comm, hs₀]
    simp only [show ∀ j, i + 1 + j = i + (j + 1) from fun j => by omega] at hh
    exact (Nat.add_le_add le_rfl hh).trans (score_stack_step a X i k (r i) (t i))

/-- Number of descendants needed from the next row, using only the
reserved ranks. This identifies the finite row sum used by the split. -/
theorem row_generation_reserved (b : Fin (2*m+1)) :
    (generation a (row X i 0 b.val)).length =
      reservedGeneration b (fun j => counts a X (i,j.val+1)) := by
  rw [row_generation_length, reservedGeneration]
  symm
  refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · exact fun j hj => mem_range.mpr (mem_filter.mp hj).2
  · exact fun _ _ _ _ he => Fin.ext he
  · intro j hj
    have hj' := mem_range.mp hj
    exact ⟨⟨j, by omega⟩, mem_filter.mpr ⟨mem_univ _, hj'⟩, rfl⟩
  · exact fun _ _ => rfl

@[simp] theorem score_empty : score a [] = 0 := by
  obtain ⟨s, hs, he⟩ := score_attained a []
  have h := he.ge.trans hs.order.length_le
  simpa [preorder] using h

end KiwiLean.P5a.Forest

namespace KiwiLean.P5a.Query.Window

open Forest Finset

variable {k m h : ℕ} {δ u : ℝ} (w : Window k m h δ) (a : ℕ) (X : Grid → Tree)

/-- The actual next active count equals the generation size in the
reserved suffix, without any restriction on the full generation size. -/
theorem count_next_row (u : ℝ) (i : ℕ) :
    w.count u (counts a X) (i+1) =
      (generation a (Forest.row X i 0 (w.reserve u (counts a X) i))).length := by
  rw [count_step, reserve]
  exact (row_generation_reserved a X i m _).symm

/-- Simultaneous comparison of the successful split with the depth-`k*a`
forest obtained by grafting the full rows. On failure all child scores
vanish, so the same inequality holds unconditionally. -/
theorem child_scores_le_stack (hu : u ≤ m) :
    (∑ i ∈ range k, score a (Forest.row X i (w.reserve u (counts a X) i)
      (w.child u (counts a X) i))) ≤ score (k*a) (stack a X 0 k m) := by
  by_cases hg : w.good u (counts a X)
  · have hb (i : ℕ) (hi : i < k) : w.count u (counts a X) i =
        w.reserve u (counts a X) i + w.child u (counts a X) i := by
      rw [child, ite_eq_left hg, Nat.add_sub_of_le (w.reserve_le hg hu hi)]
    have he := score_stack a X 0 k (w.count u (counts a X)) (w.reserve u (counts a X))
      (w.child u (counts a X)) (fun j hj => by simpa using hb j hj)
      (fun j _ => by simpa using w.count_next_row a X u j)
    simpa only [Nat.zero_add, show w.count u (counts a X) 0 = m from rfl] using he
  · simp [child, hg, Forest.row]

end KiwiLean.P5a.Query.Window
