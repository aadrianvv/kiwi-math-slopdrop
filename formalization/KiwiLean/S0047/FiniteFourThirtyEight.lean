import KiwiLean.S0047.FiniteFourComplete
import KiwiLean.S0047.FiniteFastCharacter
import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.CompactSmallCharSound

/-! The two remaining narrow four-row labels in degree 38. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

private theorem turn38_seed {n a b c d : ℕ} (u : List ℕ)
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

set_option maxHeartbeats 0
set_option maxRecDepth 15000




theorem turn38_low : Both (rowsShape [6,4,1]) (four 3 3 3 2) :=
  turn38_seed (n:=11) [6,4,1] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms turn38_low

theorem turn38_high : Both (rowsShape [6,5,3]) (four 4 4 3 3) :=
  turn38_seed (n:=14) [6,5,3] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
#print axioms turn38_high

private theorem packet_low : TurnFits 28 [6,4,1] [6,5,4,3,3,2,2,1,1] 6 := by decide +kernel
private theorem packet_high : TurnFits 28 [6,5,3] [6,4,3,3,2,2,2,1,1] 6 := by decide +kernel

attribute [local irreducible] finiteSource signedMultiplicity in
theorem four_thirty_eight {μ : YoungDiagram} (t : Tableau 38 μ) (height : μ.colLen 0 = 4) :
    Both (finiteSource 28) μ := by
  by_cases room : 11 ≤ μ.rowLen 0
  · exact four_actual 28 (by decide) t height (Or.inr room)
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have card : μ.card = 38 := by simpa using (Fintype.card_congr t).symm
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,card] at E
  by_cases q : μ.rowLen 2 = 10
  · exact turned_four (i:=28) turn38_low le_rfl le_rfl (by decide) t height
      (by omega) (by omega) (by omega) (by omega) packet_low (by omega)
  exact turned_four (i:=28) turn38_high le_rfl (by decide) le_rfl t height
    (by omega) (by omega) (by omega) (by omega) packet_high (by omega)

#print axioms four_thirty_eight
end
end KiwiLean.S0047.FiniteCore
