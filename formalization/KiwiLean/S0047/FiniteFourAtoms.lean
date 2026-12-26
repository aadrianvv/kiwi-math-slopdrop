import KiwiLean.S0047.FiniteFourThirtyEight
import KiwiLean.S0047.FiniteFastCharacter
import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.CompactSmallCharSound

/-! Signed four-row packets and their composition at either orientation of the source. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

theorem four_double {n a b c d : ℕ} (u : List ℕ)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (p : 0 < d)
    (size : u.sum = n) (size' : a+b+c+d=n) (small : n ≤ 14)
    (check : ∀ q : Bool, 0 < quickRowNumerator n directEndpoint u [a,b,c,d] q) :
    Both (rowsShape u) (four a b c d) := by
  let A := ofRowLens u sort
  have E : A.rowLens = u := rowLens_ofRowLens_eq_self pos
  have S : rowsShape u = A := by rw [←E,rowsShape_rowLens]
  have C : A.card = n := by rw [←sum_rowLens_eq_card,E,size]
  have T : (four a b c d).card = n := by
    rw [←sum_rowLens_eq_card,four_rows h k l p]
    simpa [Nat.add_assoc] using size'
  let r := canonicalTableau A C
  let t := canonicalTableau _ T
  have ev : RowEvaluatorCorrect 14 directEndpoint := directEndpoint_correct 14
  rw [S]
  intro q
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q directEndpoint (ev.genuine small r) (ev.genuine small t)
  rw [E,four_rows h k l p,←quickRowNumerator_eq]
  exact check q

theorem four_single {n a b c d : ℕ} (u : List ℕ) (q : Bool)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (p : 0 < d)
    (size : u.sum = n) (size' : a+b+c+d=n) (small : n ≤ 14)
    (check : 0 < quickRowNumerator n directEndpoint u [a,b,c,d] q) :
    SomeSign (rowsShape u) (four a b c d) := by
  let A := ofRowLens u sort
  have E : A.rowLens = u := rowLens_ofRowLens_eq_self pos
  have S : rowsShape u = A := by rw [←E,rowsShape_rowLens]
  have C : A.card = n := by rw [←sum_rowLens_eq_card,E,size]
  have T : (four a b c d).card = n := by
    rw [←sum_rowLens_eq_card,four_rows h k l p]
    simpa [Nat.add_assoc] using size'
  let r := canonicalTableau A C
  let t := canonicalTableau _ T
  have ev : RowEvaluatorCorrect 14 directEndpoint := directEndpoint_correct 14
  rw [S]
  refine ⟨q,?_⟩
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q directEndpoint (ev.genuine small r) (ev.genuine small t)
  rw [E,four_rows h k l p,←quickRowNumerator_eq]
  exact check


open OAI.Saxl.Columns
theorem four_join {u v w : List ℕ} {a b c d e f g h : ℕ}
    (A : Both (rowsShape u) (four a b c d))
    (B : SomeSign (rowsShape v) (four e f g h))
    (ord : b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ f ≤ e ∧ g ≤ f ∧ h ≤ g)
    (test : (u++v).Perm w ∨ ConjugateTable (u++v) w) :
    Both (rowsShape w) (four (a+e) (b+f) (c+g) (d+h)) := by
  obtain ⟨ab,bc,cd,ef,fg,gh⟩ := ord
  have E : hAdd (four a b c d) (four e f g h) = four (a+e) (b+f) (c+g) (d+h) := by
    apply eq_of_rows
    intro i
    rw [hAdd_row,four_row ab bc cd,four_row ef fg gh,
      four_row (by omega) (by omega) (by omega)]
    split_ifs <;> omega
  have C := A.vertical B
  rw [←rowsShape_append,E] at C
  rcases test with perm|turn
  · rwa [rowsShape_perm perm] at C
  intro q
  rw [←source_turn turn]
  exact (C q).source_transpose

theorem four_from_rows {i : Fin 55} {μ : YoungDiagram} {a b c d : ℕ}
    (A : Both (rowsShape (finiteSourceRows i)) (four a b c d))
    (height : μ.colLen 0 = 4)
    (h : μ.rowLen 0 = a ∧ μ.rowLen 1 = b ∧ μ.rowLen 2 = c ∧ μ.rowLen 3 = d) :
    Both (finiteSource i) μ := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  have E : four (μ.rowLen 0) (μ.rowLen 1) (μ.rowLen 2) (μ.rowLen 3) = μ := by
    apply eq_of_rows
    intro i
    rw [four_row (μ.rowLen_anti 0 1 (by decide)) (μ.rowLen_anti 1 2 (by decide))
      (μ.rowLen_anti 2 3 (by decide))]
    by_cases small : i < 4
    · interval_cases i <;> simp
    rw [rowLen_zero_of_height_le μ (by omega : μ.colLen 0 ≤ i)]
    split_ifs <;> omega
  rwa [E,source_as_rows] at A

#print axioms four_join
#print axioms four_from_rows
end
end KiwiLean.S0047.FiniteCore
