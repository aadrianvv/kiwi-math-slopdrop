import KiwiLean.S0047.FiniteSixTransfer
import KiwiLean.S0047.FiniteFastCharacter
import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.CompactSmallCharSound

/-! Signed six-row packets and their composition at either orientation of the source. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

private theorem padded_rows (ν : YoungDiagram) (L : ℕ) (h : ν.colLen 0 ≤ L) :
    ((List.range L).map ν.rowLen).filter (0 < ·) = ν.rowLens := by
  induction L, h using Nat.le_induction with
  | base =>
    change ν.rowLens.filter _ = ν.rowLens
    exact List.filter_eq_self.mpr fun x hx => decide_eq_true (ν.pos_of_mem_rowLens x hx)
  | succ L hL ih =>
    rw [List.range_succ,List.map_append,List.filter_append,ih]
    simp [rowLen_eq_zero_of_colLen_le hL]

lemma six_rows_padded {a b c d z y : ℕ} (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (m : z ≤ d) (p : y ≤ z) :
    (six a b c d z y).rowLens = [a,b,c,d,z,y].filter (0 < ·) := by
  rw [←padded_rows _ _ (six_height ..),show List.range 6 = [0,1,2,3,4,5] by decide]
  simp [six_row h k l m p]

theorem six_double {n a b c d z y : ℕ} (u : List ℕ)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (m : z ≤ d) (p : y ≤ z)
    (size : u.sum = n) (size' : a+b+c+d+z+y=n) (small : n ≤ 15)
    (check : ∀ q : Bool, 0 < quickRowNumerator n directEndpoint u ([a,b,c,d,z,y].filter (0 < ·)) q) :
    Both (rowsShape u) (six a b c d z y) := by
  let A := ofRowLens u sort
  have E : A.rowLens = u := rowLens_ofRowLens_eq_self pos
  have S : rowsShape u = A := by rw [←E,rowsShape_rowLens]
  have C : A.card = n := by rw [←sum_rowLens_eq_card,E,size]
  have T : (six a b c d z y).card = n := by
    rw [←rowPrefix_eq_card _ (six_height ..)]
    simpa [rowPrefix,sum_range_succ,six_row h k l m p] using size'
  let r := canonicalTableau A C
  let t := canonicalTableau _ T
  have ev : RowEvaluatorCorrect 15 directEndpoint := directEndpoint_correct 15
  rw [S]
  intro q
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q directEndpoint (ev.genuine small r) (ev.genuine small t)
  rw [E,six_rows_padded h k l m p,←quickRowNumerator_eq]
  exact check q

theorem six_single {n a b c d z y : ℕ} (u : List ℕ) (q : Bool)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (m : z ≤ d) (p : y ≤ z)
    (size : u.sum = n) (size' : a+b+c+d+z+y=n) (small : n ≤ 15)
    (check : 0 < quickRowNumerator n directEndpoint u ([a,b,c,d,z,y].filter (0 < ·)) q) :
    SomeSign (rowsShape u) (six a b c d z y) := by
  let A := ofRowLens u sort
  have E : A.rowLens = u := rowLens_ofRowLens_eq_self pos
  have S : rowsShape u = A := by rw [←E,rowsShape_rowLens]
  have C : A.card = n := by rw [←sum_rowLens_eq_card,E,size]
  have T : (six a b c d z y).card = n := by
    rw [←rowPrefix_eq_card _ (six_height ..)]
    simpa [rowPrefix,sum_range_succ,six_row h k l m p] using size'
  let r := canonicalTableau A C
  let t := canonicalTableau _ T
  have ev : RowEvaluatorCorrect 15 directEndpoint := directEndpoint_correct 15
  rw [S]
  refine ⟨q,?_⟩
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q directEndpoint (ev.genuine small r) (ev.genuine small t)
  rw [E,six_rows_padded h k l m p,←quickRowNumerator_eq]
  exact check


theorem six_join {u v w : List ℕ} {a b c d e f g h z t y x : ℕ}
    (A : Both (rowsShape u) (six a b c d z y))
    (B : SomeSign (rowsShape v) (six e f g h t x))
    (ord : b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ z ≤ d ∧ y ≤ z ∧ f ≤ e ∧ g ≤ f ∧ h ≤ g ∧ t ≤ h ∧ x ≤ t)
    (test : (u++v).Perm w ∨ ConjugateTable (u++v) w) :
    Both (rowsShape w) (six (a+e) (b+f) (c+g) (d+h) (z+t) (y+x)) := by
  obtain ⟨ab,bc,cd,dz,zy,ef,fg,gh,ht,tx⟩ := ord
  have E : hAdd (six a b c d z y) (six e f g h t x) = six (a+e) (b+f) (c+g) (d+h) (z+t) (y+x) := by
    apply eq_of_rows
    intro i
    rw [hAdd_row,six_row ab bc cd dz zy,six_row ef fg gh ht tx,
      six_row (by omega) (by omega) (by omega) (by omega) (by omega)]
    split_ifs <;> omega
  have C := A.vertical B
  rw [←rowsShape_append,E] at C
  rcases test with perm|turn
  · rwa [rowsShape_perm perm] at C
  intro q
  rw [←source_turn turn]
  exact (C q).source_transpose

theorem six_from_rows {i : Fin 55} {μ : YoungDiagram} {a b c d z y : ℕ}
    (A : Both (rowsShape (finiteSourceRows i)) (six a b c d z y))
    (height : μ.colLen 0 = 6)
    (h : μ.rowLen 0 = a ∧ μ.rowLen 1 = b ∧ μ.rowLen 2 = c ∧ μ.rowLen 3 = d ∧ μ.rowLen 4 = z ∧ μ.rowLen 5 = y) :
    Both (finiteSource i) μ := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  have E : six (μ.rowLen 0) (μ.rowLen 1) (μ.rowLen 2) (μ.rowLen 3) (μ.rowLen 4) (μ.rowLen 5) = μ := by
    apply eq_of_rows
    intro i
    rw [six_row (μ.rowLen_anti 0 1 (by decide)) (μ.rowLen_anti 1 2 (by decide))
      (μ.rowLen_anti 2 3 (by decide)) (μ.rowLen_anti 3 4 (by decide)) (μ.rowLen_anti 4 5 (by decide))]
    by_cases small : i < 6
    · interval_cases i <;> simp
    rw [rowLen_zero_of_height_le μ (by omega : μ.colLen 0 ≤ i)]
    split_ifs <;> omega
  rwa [E,source_as_rows] at A

#print axioms six_join
#print axioms six_from_rows
end
end KiwiLean.S0047.FiniteCore
