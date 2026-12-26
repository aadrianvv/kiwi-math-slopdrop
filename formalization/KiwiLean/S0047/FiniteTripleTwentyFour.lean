import KiwiLean.S0047.FiniteLowTripleSeeds
import KiwiLean.S0047.FiniteFastCharacter
import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.CompactSmallCharSound

/-! Assemble the (8,8,8) rectangle from three packets. Only the middle
packet must carry both signs. The other two have opposite fixed signs. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

private theorem single_seed {n a b c : ℕ} (u : List ℕ) (q : Bool)
    (sort : u.SortedGE) (pos : ∀ i ∈ u, 0 < i)
    (h : b ≤ a) (k : c ≤ b) (p : 0 < c)
    (size : u.sum = n) (size' : a+b+c=n) (small : n ≤ 12)
    (check : 0 < quickRowNumerator n directEndpoint u [a,b,c] q) :
    SomeSign (rowsShape u) (three a b c) := by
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

set_option maxHeartbeats 0
set_option maxRecDepth 15000




private theorem six_single : SomeSign (rowsShape [4,2]) (three 2 2 2) :=
  single_seed (n:=6) [4,2] true (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem nine_single : SomeSign (rowsShape [3,3,3]) (three 3 3 3) :=
  single_seed (n:=9) [3,3,3] false (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

open OAI.Saxl.Columns
theorem rectangle_twenty_four : Both (finiteSource 14) (three 8 8 8) := by
  have B := triple_square_five.vertical nine_single
  rw [←rowsShape_append] at B
  have T : ConjugateTable ([5,2,1,1]++[3,3,3]) [7,5,4,1,1] := by decide +kernel
  have C : Both (rowsShape [7,5,4,1,1]) (hAdd (three 3 3 3) (three 3 3 3)) := by
    intro q
    rw [←source_turn T]
    exact (B q).source_transpose
  have R := C.vertical six_single
  have P : ([7,5,4,1,1]++[4,2]).Perm (finiteSourceRows 14) := by decide +kernel
  rw [←rowsShape_append,rowsShape_perm P,source_as_rows] at R
  have E : hAdd (hAdd (three 3 3 3) (three 3 3 3)) (three 2 2 2) = three 8 8 8 := by
    apply eq_of_rows
    intro i
    simp only [hAdd_row,three,rect_row]
    split_ifs <;> omega
  rwa [E] at R

#print axioms rectangle_twenty_four
end
end KiwiLean.S0047.FiniteCore
