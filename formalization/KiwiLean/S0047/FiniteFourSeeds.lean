import KiwiLean.S0047.FiniteFourTransfer
import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.CompactSmallCharSound

/-! The four-row seed bank uses only the existing degree-ten spectrum. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

private theorem four_seed {n a b c d : ℕ} (u : List ℕ)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (p : 0 < d)
    (size : u.sum = n) (size' : a+b+c+d=n) (small : n ≤ 10)
    (check : ∀ q : Bool, 0 < quickRowNumerator n tenChar u [a,b,c,d] q) :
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
  have ev : RowEvaluatorCorrect 10 tenChar := compactChar_correct 0
  rw [S]
  intro q
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q tenChar (ev.genuine small r) (ev.genuine small t)
  rw [E,four_rows h k l p,←quickRowNumerator_eq]
  exact check q

set_option maxHeartbeats 0
set_option maxRecDepth 15000


theorem four_lower : Both (rowsShape [3,2,1]) (four 2 2 1 1) :=
  four_seed (n:=6) [3,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem four_upper : Both (rowsShape [3,2,1]) (four 3 1 1 1) :=
  four_seed (n:=6) [3,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem four_near : Both (rowsShape [4,3,2,1]) (four 3 3 3 1) :=
  four_seed (n:=10) [4,3,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem four_rectangle : Both (rowsShape [4,2,1,1]) (four 2 2 2 2) :=
  four_seed (n:=8) [4,2,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms four_lower
#print axioms four_upper
#print axioms four_near
#print axioms four_rectangle
end
end KiwiLean.S0047.FiniteCore
