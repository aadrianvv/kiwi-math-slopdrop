import KiwiLean.S0047.FiniteSixAtoms
import KiwiLean.S0047.FiniteShortNumerator

/-! Ordered class sums using the shorter orientation at both inputs. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

theorem six_short_double {n a b c d z y : ℕ} (u : List ℕ)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (m : z ≤ d) (p : y ≤ z)
    (size : u.sum = n) (size' : a+b+c+d+z+y=n)
    (check : ∀ q : Bool, 0 < shortNumerator n u ([a,b,c,d,z,y].filter (0 < ·)) q) :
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
  rw [S]
  intro q
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q shorterEndpoint (shorter_genuine r) (shorter_genuine t)
  rw [E,six_rows_padded h k l m p,←short_numerator_eq]
  exact check q

theorem six_short_single {n a b c d z y : ℕ} (u : List ℕ) (q : Bool)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (m : z ≤ d) (p : y ≤ z)
    (size : u.sum = n) (size' : a+b+c+d+z+y=n)
    (check : 0 < shortNumerator n u ([a,b,c,d,z,y].filter (0 < ·)) q) :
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
  rw [S]
  refine ⟨q,?_⟩
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q shorterEndpoint (shorter_genuine r) (shorter_genuine t)
  rw [E,six_rows_padded h k l m p,←short_numerator_eq]
  exact check


#print axioms six_short_double
#print axioms six_short_single
end
end KiwiLean.S0047.FiniteCore
