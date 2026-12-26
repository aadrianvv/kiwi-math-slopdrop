import KiwiLean.S0047.FiniteFiveAtoms
import KiwiLean.S0047.FiniteFourAtoms

/-! Single-sign packets padded with zeros for five-row paths. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem five_pad_four {a b c d : ℕ} (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) :
    five a b c d 0 = four a b c d := by
  apply eq_of_rows
  intro i
  rw [five_row h k l (Nat.zero_le _),four_row h k l]
  split_ifs <;> omega


theorem five_pad_three {n a b c : ℕ} (u : List ℕ) (q : Bool)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (p : 0 < c)
    (size : u.sum = n) (size' : a+b+c=n) (small : n ≤ 12)
    (check : 0 < quickRowNumerator n directEndpoint u [a,b,c] q) :
    SomeSign (rowsShape u) (five a b c 0 0) := by
  have E : five a b c 0 0 = three a b c := by
    apply eq_of_rows
    intro i
    rw [five_row h k (Nat.zero_le _) (Nat.zero_le _),three_row h k]
    split_ifs <;> omega
  rw [E]
  let A := ofRowLens u sort
  have E : A.rowLens = u := rowLens_ofRowLens_eq_self pos
  have S : rowsShape u = A := by rw [←E,rowsShape_rowLens]
  have C : A.card = n := by rw [←sum_rowLens_eq_card,E,size]
  have T : (three a b c).card = n := by
    rw [←sum_rowLens_eq_card,three_rows h k p]
    simpa [Nat.add_assoc] using size'
  let r := canonicalTableau A C
  let t := canonicalTableau _ T
  have ev : RowEvaluatorCorrect 12 directEndpoint := directEndpoint_correct 12
  rw [S]
  refine ⟨q,?_⟩
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q directEndpoint (ev.genuine small r) (ev.genuine small t)
  rw [E,three_rows h k p,←quickRowNumerator_eq]
  exact check

#print axioms five_pad_three
end
end KiwiLean.S0047.FiniteCore
