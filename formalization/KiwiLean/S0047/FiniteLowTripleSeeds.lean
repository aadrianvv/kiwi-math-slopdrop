import KiwiLean.S0047.FiniteEarlyTriple
import KiwiLean.S0047.FiniteFastCharacter
import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.CompactSmallCharSound

/-! Three-row packets for the last low-degree strip cases. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

private theorem low_seed {n a b c : ℕ} (u : List ℕ)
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



theorem low_step : Both (rowsShape [4,2]) (three 3 2 1) :=
  low_seed (n:=6) [4,2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms low_step

theorem low_rect : Both (rowsShape [5,4,2,1]) (three 4 4 4) :=
  low_seed (n:=12) [5,4,2,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms low_rect

theorem low_edge : Both (rowsShape [5,3,1]) (three 4 4 1) :=
  low_seed (n:=9) [5,3,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms low_edge

theorem low_gap : Both (rowsShape [5,4,1]) (three 4 4 2) :=
  low_seed (n:=10) [5,4,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms low_gap

theorem low_top : Both (rowsShape [5,4,1]) (three 5 4 1) :=
  low_seed (n:=10) [5,4,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms low_top

theorem low_close : Both (rowsShape [5,4,1]) (three 4 3 3) :=
  low_seed (n:=10) [5,4,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms low_close

theorem low_wide : Both (rowsShape [6,4,2]) (three 5 5 2) :=
  low_seed (n:=12) [6,4,2] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms low_wide
end
end KiwiLean.S0047.FiniteCore
