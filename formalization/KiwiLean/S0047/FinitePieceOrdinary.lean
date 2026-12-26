import KiwiLean.S0047.FinitePairSum

/-! Ordinary occurrences suffice for one factor of a signed product.
Adding the two signed sums cancels the character at the squared class. -/
namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 1500000

def ordinaryTerm (n : ℕ) (u v c : List ℕ) : ℤ :=
  let x := scanShort u c
  if x=0 then 0 else
    (classSize n (rowCutType c):ℤ) * x^2 * scanShort v c

theorem pair_add (n : ℕ) (u v : List ℕ) :
    shortNumerator n u v true + shortNumerator n u v false =
    2*((quickPartitionRows n n).map (ordinaryTerm n u v)).sum := by
  unfold shortNumerator ordinaryTerm
  rw [scanShort_eq]
  induction quickPartitionRows n n with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    rw [add_add_add_comm,ih]
    conv_rhs => rw [mul_add]
    congr 1
    by_cases h : shorterEndpoint u c = 0 <;> simp [h]
    ring

theorem ordinary {n : ℕ} (s a v : List ℕ)
    (sort : s.SortedGE) (pos : ∀ i ∈ s, 0 < i)
    (turn : ShortTurn a v) (size : s.sum = n) (size' : v.sum = n)
    (check : 0 < ((quickPartitionRows n n).map (ordinaryTerm n s v)).sum) :
    SomeSign (rowsShape s) (columnShape a) := by
  have E := pair_add n s v
  by_cases H : 0 < shortNumerator n s v true
  · exact route_atom s a v true sort pos turn size size' H
  exact route_atom s a v false sort pos turn size size' (by omega)

#print axioms ordinary
end
end KiwiLean.S0047.FiniteCore.Pieces
