import KiwiLean.S0047.FiniteTurnedTriple
import KiwiLean.S0047.FiniteFastCharacter
import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.CompactSmallCharSound

/-! Six additional small signed seeds for three-row packets. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

private theorem early_seed {n a b c : ℕ} (u : List ℕ)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (p : 0 < c)
    (size : u.sum = n) (size' : a+b+c=n) (small : n ≤ 12)
    (check : ∀ q : Bool, 0 < quickRowNumerator n directEndpoint u [a,b,c] q) :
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
  have ev : RowEvaluatorCorrect 12 directEndpoint := directEndpoint_correct 12
  rw [S]
  intro q
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q directEndpoint (ev.genuine small r) (ev.genuine small t)
  rw [E,three_rows h k p,←quickRowNumerator_eq]
  exact check q

set_option maxHeartbeats 0
set_option maxRecDepth 15000


theorem early_upper : Both (rowsShape [4,2,1]) (three 3 2 2) :=
  early_seed (n:=7) [4,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms early_upper

theorem early_lower : Both (rowsShape [4,2,1]) (three 3 3 1) :=
  early_seed (n:=7) [4,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms early_lower

theorem early_square : Both (rowsShape [4,2,2,1]) (three 3 3 3) :=
  early_seed (n:=9) [4,2,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms early_square

theorem early_offset : Both (rowsShape [5,3,2]) (three 4 3 3) :=
  early_seed (n:=10) [5,3,2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms early_offset

theorem early_thirty : Both (rowsShape [6,4,2]) (three 4 4 4) :=
  early_seed (n:=12) [6,4,2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms early_thirty

theorem early_thirty_three : Both (rowsShape [7,3,2]) (three 4 4 4) :=
  early_seed (n:=12) [7,3,2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms early_thirty_three
end
end KiwiLean.S0047.FiniteCore
