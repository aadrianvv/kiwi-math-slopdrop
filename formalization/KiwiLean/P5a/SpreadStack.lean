import KiwiLean.P5a.SpreadScore

/-! A reusable forest score interface. The lifting property only
needs one direction, so a score can include local eligibility tests
that stay valid when the forest is embedded in a bigger one. -/
namespace KiwiLean.P5a.Forest.Spread
open MeasureTheory Query Finset
noncomputable section

structure Pay where
  val : ℕ → List Tree → ℝ
  pos : ∀ a f, 0 ≤ val a f
  empty : ∀ a, val a [] = 0
  bounded : ∀ a, ∃ C : ℝ, ∀ f, val a f ≤ C
  lift : ∀ a f g, val a f ≤ val a (graft a f g)
  concat : ∀ a b f g, val a f + val b (generation a g) ≤ val (a+b) (f ++ g)

def packedPay (B : ℕ) : Pay where
  val a f := 2 * (best B a f : ℝ)
  pos a f := by positivity
  empty a := by simp
  bounded a := ⟨2*(↑(B*a) : ℝ),fun f ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (upper B a f)) (by norm_num)⟩
  lift a f g := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (graft_le B a f g)) (by norm_num)
  concat a b f g := by
    rw [← mul_add,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (best_concat B a b f g)) (by norm_num)

namespace Pay
variable (P : Pay)

def average (a m : ℕ) := ∫ f, P.val a f ∂(forestLaw (treeLaw a) m).toMeasure

theorem integrable (a m : ℕ) :
    Integrable (P.val a) (forestLaw (treeLaw a) m).toMeasure := by
  obtain ⟨C,hC⟩ := P.bounded a
  exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
    (ae_of_all _ fun f ↦ (Real.norm_of_nonneg (P.pos a f)).le.trans (hC f))

@[simp] theorem average_zero (a : ℕ) : P.average a 0 = 0 := by
  simp [average,PMF.toMeasure_pure,P.empty]

section
variable (a : ℕ) (X : Grid → Tree) (i k b c : ℕ)

theorem stack_bound_step :
    P.val a (row X i b c) +
      P.val (k*a) (stack a X (i+1) k (generation a (row X i 0 b)).length) ≤
    P.val ((k+1)*a) (stack a X i (k+1) (b+c)) := by
  obtain ⟨g, hg⟩ := stack_suffix a X (i+1) k (generation a (row X i 0 b)).length
    (generation a (row X i b c)).length
  have hl : g.length = (generation a (row X i b c)).length := by
    have he := congrArg List.length hg
    rw [List.length_append, stack_length, stack_length] at he
    omega
  rw [stack, row_add, generation_append, List.length_append,
    Nat.add_comm (generation a (row X i b c)).length, ← hg, graft_append hl,
    Nat.succ_mul, Nat.add_comm (k*a) a]
  have h := P.concat a (k*a) (graft a (row X i b c) g)
    (graft a (row X i 0 b) (stack a X (i+1) k (generation a (row X i 0 b)).length))
  rw [generation_graft (stack_length _ _ _ _ _)] at h
  exact (add_le_add (P.lift a (row X i b c) g) le_rfl).trans h

/-- The comparison is deterministic and works for any schedule satisfying
the count recursion. The reserves may depend on the entire array. -/
theorem stack_bound (N r t : ℕ → ℕ)
    (hs : ∀ j < k, N (i+j) = r (i+j) + t (i+j))
    (hn : ∀ j < k, N (i+j+1) = (generation a (row X (i+j) 0 (r (i+j)))).length) :
    (∑ j ∈ range k, P.val a (row X (i+j) (r (i+j)) (t (i+j)))) ≤
      P.val (k*a) (stack a X i k (N i)) := by
  induction k generalizing i with
  | zero => simp [P.pos]
  | succ k ih =>
    have hs₀ := hs 0 (Nat.succ_pos k)
    have hn₀ := hn 0 (Nat.succ_pos k)
    simp only [Nat.add_zero] at hs₀ hn₀
    have hh := ih (i+1)
      (fun j hj => by rw [Nat.add_right_comm]; exact hs (j+1) (by omega))
      (fun j hj => by rw [Nat.add_right_comm i 1 j]; exact hn (j+1) (by omega))
    rw [hn₀] at hh
    rw [sum_range_succ', Nat.add_zero, hs₀]
    conv_lhs => rw [add_comm]
    simp only [show ∀ j, i + 1 + j = i + (j + 1) from fun j => by omega] at hh
    exact (add_le_add le_rfl hh).trans (stack_bound_step P a X i k (r i) (t i))

end

variable {k m h : ℕ} {δ u : ℝ} (w : Window k m h δ) (a : ℕ) (X : Grid → Tree)

theorem rows_le_stack (hu : u ≤ m) :
    (∑ i ∈ range k, P.val a (Forest.row X i (w.reserve u (counts a X) i)
      (w.child u (counts a X) i))) ≤ P.val (k*a) (stack a X 0 k m) := by
  by_cases hg : w.good u (counts a X)
  · have hb (i : ℕ) (hi : i < k) : w.count u (counts a X) i =
        w.reserve u (counts a X) i + w.child u (counts a X) i := by
      rw [Window.child, ite_eq_left hg, Nat.add_sub_of_le (w.reserve_le hg hu hi)]
    have he := stack_bound P a X 0 k (w.count u (counts a X)) (w.reserve u (counts a X))
      (w.child u (counts a X)) (fun j hj => by simpa using hb j hj)
      (fun j _ => by simpa using w.count_next_row a X u j)
    simpa only [Nat.zero_add, show w.count u (counts a X) 0 = m from rfl] using he
  · simp [Window.child, hg, Forest.row,P.empty,P.pos]

end Pay
#print axioms Pay.rows_le_stack
end
end KiwiLean.P5a.Forest.Spread