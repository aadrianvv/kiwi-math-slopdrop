import KiwiLean.S0047.FiniteRadiusOptimal

/-! Restore two three-cell columns from two copies of the ordinary
degree-three square, transposing the source between insertions. -/
namespace KiwiLean.S0047.FiniteCore.Nine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 1500000

private theorem stair_rows : (staircase 9).rowLens = [9,8,7,6,5,4,3,2,1] := by
  have E : (staircase 9).colLen = (staircase 9).rowLen := by
    funext j
    rw [←rowLen_transpose,staircase_transpose]
  rw [←staircase_transpose 9,←true_columns,staircase_rowLen,E]
  simp only [show (staircase 9).rowLen = fun i => 9-i from funext (staircase_rowLen 9)]
  rfl

attribute [local irreducible] signedMultiplicity staircase in
private theorem restore {ν : YoungDiagram} (A : Both (staircase 9) ν) :
    Both (finiteSource 41) (hAdd (columnShape [3,3]) ν) := by
  have atom := route_atom (n:=3) [2,1] [3] [1,1,1] false (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have S : rowsShape [9,8,7,6,5,4,3,2,1] = staircase 9 := by
    rw [←stair_rows,rowsShape_rowLens]
  rw [←S] at A
  have B := A.vertical atom
  rw [←rowsShape_append] at B
  let mid := [11,9,7,6,5,4,3,2,1]
  have F : ShortTurn ([9,8,7,6,5,4,3,2,1]++[2,1]) mid := by decide
  have C : Both (rowsShape mid) (hAdd ν (columnShape [3])) := by
    intro q
    rw [←source_turn (short_turn F)]
    exact (B q).source_transpose
  have D := C.vertical atom
  have P : (mid++[2,1]).Perm (finiteSource 41).rowLens := by
    rw [show (finiteSource 41).rowLens = finiteSourceRows 41 from
      rowLens_ofRowLens_eq_self (by decide : ∀ i ∈ finiteSourceRows 41,0 < i)]
    decide +kernel
  have R : hAdd (hAdd ν (columnShape [3])) (columnShape [3]) =
      hAdd (columnShape [3,3]) ν := by
    apply eq_of_rows
    intro k
    simp only [hAdd_row,columnShape_rowLen,List.countP_cons,List.countP_nil]
    omega
  rwa [←rowsShape_append,rowsShape_perm P,rowsShape_rowLens,R] at D

theorem three_shift {μ : YoungDiagram} (size : μ.card = 51)
    (height : 5 ≤ μ.colLen 0) (width : 6 ≤ μ.rowLen 0)
    (extra : μ.rowLen 3+2 ≤ μ.rowLen 2) : Both (finiteSource 41) μ := by
  let τ := columnShape [3,3]
  have E : τ.rowLen 0 = 2 := by simp [τ,columnShape_rowLen]
  have F : τ.rowLen 1 = 2 := by simp [τ,columnShape_rowLen]
  have Z : τ.rowLen 2 = 2 := by simp [τ,columnShape_rowLen]
  have G : τ.rowLen 3 = 0 := by simp [τ,columnShape_rowLen]
  have fit : GapFits τ μ := by
    have H : τ.colLen 0 ≤ 3 := by
      by_contra! h
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)
      omega
    intro i hi
    have := μ.rowLen_anti 0 1 (by decide)
    have := μ.rowLen_anti 1 2 (by decide)
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl|rfl|rfl
    · change μ.rowLen 1 + τ.rowLen 0 ≤ μ.rowLen 0 + τ.rowLen 1
      omega
    · change μ.rowLen 2 + τ.rowLen 1 ≤ μ.rowLen 1 + τ.rowLen 2
      omega
    · change μ.rowLen 3 + τ.rowLen 2 ≤ μ.rowLen 2 + τ.rowLen 3
      omega
  obtain ⟨ν,eq,_⟩ := gap_split fit
  have mass : ν.card = (staircase 9).card := by
    rw [←eq,hAdd_card,show τ.card = 6 by unfold τ;rw [columnShape_card];rfl] at size
    rw [staircase_card]
    omega
  have req : ExteriorRequired ν := by
    have H := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 3 < μ.colLen 0))
    rw [←eq,hAdd_row,G] at H
    rw [←eq,hAdd_row,E] at width
    have T : 3 < ν.colLen 0 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 0 < ν.rowLen 3))
    unfold ExteriorRequired
    omega
  let r := canonicalTableau ν mass
  have P := (staircase_complete (m:=9) (by decide)).double_required ν r req
  rw [←eq]
  apply restore
  intro q
  exact Occurs.from_one (stairTableau 9) r (by cases q <;> first | exact P.1 | exact P.2)

#print axioms three_shift
end
end KiwiLean.S0047.FiniteCore.Nine
