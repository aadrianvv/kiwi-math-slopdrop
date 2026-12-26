import KiwiLean.S0047.FiniteFourTransfer
import KiwiLean.S0047.FiniteFastCharacter
import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.CompactSmallCharSound

/-! Four-row seeds for the turned packet construction. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

private theorem turn_seed {n a b c d : ℕ} (u : List ℕ)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (p : 0 < d)
    (size : u.sum = n) (size' : a+b+c+d=n) (small : n ≤ 12)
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
  have ev : RowEvaluatorCorrect 12 directEndpoint := directEndpoint_correct 12
  rw [S]
  intro q
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q directEndpoint (ev.genuine small r) (ev.genuine small t)
  rw [E,four_rows h k l p,←quickRowNumerator_eq]
  exact check q

set_option maxHeartbeats 0
set_option maxRecDepth 15000



theorem turn_low : Both (rowsShape [5,3,1,1]) (four 3 3 3 1) :=
  turn_seed (n:=10) [5,3,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms turn_low

theorem turn_high : Both (rowsShape [5,3,1,1]) (four 3 3 2 2) :=
  turn_seed (n:=10) [5,3,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms turn_high

theorem turn_forty_eight : Both (rowsShape [7,3,2]) (four 3 3 3 3) :=
  turn_seed (n:=12) [7,3,2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms turn_forty_eight

theorem turn_forty : Both (rowsShape [6,4,1,1]) (four 3 3 3 3) :=
  turn_seed (n:=12) [6,4,1,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms turn_forty

theorem turn_forty_two : Both (rowsShape [6,4,2]) (four 3 3 3 3) :=
  turn_seed (n:=12) [6,4,2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms turn_forty_two
end
end KiwiLean.S0047.FiniteCore
