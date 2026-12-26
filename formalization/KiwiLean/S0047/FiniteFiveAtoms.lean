import KiwiLean.S0047.FiniteFiveTransfer
import KiwiLean.S0047.FiniteFastCharacter
import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.CompactSmallCharSound

/-! Signed five-row packets and their composition at either orientation of the source. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

theorem five_double {n a b c d z : ℕ} (u : List ℕ)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (m : z ≤ d) (p : 0 < z)
    (size : u.sum = n) (size' : a+b+c+d+z=n) (small : n ≤ 15)
    (check : ∀ q : Bool, 0 < quickRowNumerator n directEndpoint u [a,b,c,d,z] q) :
    Both (rowsShape u) (five a b c d z) := by
  let A := ofRowLens u sort
  have E : A.rowLens = u := rowLens_ofRowLens_eq_self pos
  have S : rowsShape u = A := by rw [←E,rowsShape_rowLens]
  have C : A.card = n := by rw [←sum_rowLens_eq_card,E,size]
  have T : (five a b c d z).card = n := by
    rw [←sum_rowLens_eq_card,five_rows h k l m p]
    simpa [Nat.add_assoc] using size'
  let r := canonicalTableau A C
  let t := canonicalTableau _ T
  have ev : RowEvaluatorCorrect 15 directEndpoint := directEndpoint_correct 15
  rw [S]
  intro q
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q directEndpoint (ev.genuine small r) (ev.genuine small t)
  rw [E,five_rows h k l m p,←quickRowNumerator_eq]
  exact check q

theorem five_single {n a b c d z : ℕ} (u : List ℕ) (q : Bool)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (m : z ≤ d) (p : 0 < z)
    (size : u.sum = n) (size' : a+b+c+d+z=n) (small : n ≤ 15)
    (check : 0 < quickRowNumerator n directEndpoint u [a,b,c,d,z] q) :
    SomeSign (rowsShape u) (five a b c d z) := by
  let A := ofRowLens u sort
  have E : A.rowLens = u := rowLens_ofRowLens_eq_self pos
  have S : rowsShape u = A := by rw [←E,rowsShape_rowLens]
  have C : A.card = n := by rw [←sum_rowLens_eq_card,E,size]
  have T : (five a b c d z).card = n := by
    rw [←sum_rowLens_eq_card,five_rows h k l m p]
    simpa [Nat.add_assoc] using size'
  let r := canonicalTableau A C
  let t := canonicalTableau _ T
  have ev : RowEvaluatorCorrect 15 directEndpoint := directEndpoint_correct 15
  rw [S]
  refine ⟨q,?_⟩
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q directEndpoint (ev.genuine small r) (ev.genuine small t)
  rw [E,five_rows h k l m p,←quickRowNumerator_eq]
  exact check


open OAI.Saxl.Columns
theorem five_join {u v w : List ℕ} {a b c d e f g h z t : ℕ}
    (A : Both (rowsShape u) (five a b c d z))
    (B : SomeSign (rowsShape v) (five e f g h t))
    (ord : b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ z ≤ d ∧ f ≤ e ∧ g ≤ f ∧ h ≤ g ∧ t ≤ h)
    (test : (u++v).Perm w ∨ ConjugateTable (u++v) w) :
    Both (rowsShape w) (five (a+e) (b+f) (c+g) (d+h) (z+t)) := by
  obtain ⟨ab,bc,cd,dz,ef,fg,gh,ht⟩ := ord
  have E : hAdd (five a b c d z) (five e f g h t) = five (a+e) (b+f) (c+g) (d+h) (z+t) := by
    apply eq_of_rows
    intro i
    rw [hAdd_row,five_row ab bc cd dz,five_row ef fg gh ht,
      five_row (by omega) (by omega) (by omega) (by omega)]
    split_ifs <;> omega
  have C := A.vertical B
  rw [←rowsShape_append,E] at C
  rcases test with perm|turn
  · rwa [rowsShape_perm perm] at C
  intro q
  rw [←source_turn turn]
  exact (C q).source_transpose

theorem five_from_rows {i : Fin 55} {μ : YoungDiagram} {a b c d z : ℕ}
    (A : Both (rowsShape (finiteSourceRows i)) (five a b c d z))
    (height : μ.colLen 0 = 5)
    (h : μ.rowLen 0 = a ∧ μ.rowLen 1 = b ∧ μ.rowLen 2 = c ∧ μ.rowLen 3 = d ∧ μ.rowLen 4 = z) :
    Both (finiteSource i) μ := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  have E : five (μ.rowLen 0) (μ.rowLen 1) (μ.rowLen 2) (μ.rowLen 3) (μ.rowLen 4) = μ := by
    apply eq_of_rows
    intro i
    rw [five_row (μ.rowLen_anti 0 1 (by decide)) (μ.rowLen_anti 1 2 (by decide))
      (μ.rowLen_anti 2 3 (by decide)) (μ.rowLen_anti 3 4 (by decide))]
    by_cases small : i < 5
    · interval_cases i <;> simp
    rw [rowLen_zero_of_height_le μ (by omega : μ.colLen 0 ≤ i)]
    split_ifs <;> omega
  rwa [E,source_as_rows] at A

#print axioms five_join
#print axioms five_from_rows
end
end KiwiLean.S0047.FiniteCore
