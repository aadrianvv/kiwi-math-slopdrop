import KiwiLean.S0047.FiniteTriplePackets
import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.CompactSmallCharSound

/-! The three-row seed bank uses only the existing degree-ten spectrum. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

private theorem triple_seed {n a b c : ℕ} (u : List ℕ)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (p : 0 < c)
    (size : u.sum = n) (size' : a+b+c=n) (small : n ≤ 10)
    (check : ∀ q : Bool, 0 < quickRowNumerator n tenChar u [a,b,c] q) :
    Both (rowsShape u) (three a b c) := by
  let A := ofRowLens u sort
  have E : A.rowLens = u := rowLens_ofRowLens_eq_self pos
  have S : rowsShape u = A := by rw [←E,rowsShape_rowLens]
  have C : A.card = n := by rw [←sum_rowLens_eq_card,E,size]
  have T : (three a b c).card = n := by
    rw [←sum_rowLens_eq_card,three_rows h k p]
    simpa [Nat.add_assoc] using size'
  let r := canonicalTableau A C
  let t := canonicalTableau _ T
  have ev : RowEvaluatorCorrect 10 tenChar := compactChar_correct 0
  rw [S]
  intro q
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q tenChar (ev.genuine small r) (ev.genuine small t)
  rw [E,three_rows h k p,←quickRowNumerator_eq]
  exact check q

set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem triple_lower : Both (rowsShape [3,1,1]) (three 2 2 1) :=
  triple_seed (n:=5) [3,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem triple_upper : Both (rowsShape [3,2,1]) (three 4 1 1) :=
  triple_seed (n:=6) [3,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem triple_near : Both (rowsShape [3,2,1,1]) (three 3 2 2) :=
  triple_seed (n:=7) [3,2,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem triple_square_four : Both (rowsShape [4,3,1,1]) (three 3 3 3) :=
  triple_seed (n:=9) [4,3,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem triple_square_five : Both (rowsShape [5,2,1,1]) (three 3 3 3) :=
  triple_seed (n:=9) [5,2,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms triple_lower
#print axioms triple_upper
#print axioms triple_near
#print axioms triple_square_four
#print axioms triple_square_five
end
end KiwiLean.S0047.FiniteCore
