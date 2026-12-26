import KiwiLean.S0047.FiniteRadiusOptimal

/-! Restore four two-cell columns from two copies of the ordinary
degree-four square, transposing the source between insertions. -/
namespace KiwiLean.S0047.FiniteCore.Radius
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 1500000

private theorem stair_rows : (staircase 10).rowLens = [10,9,8,7,6,5,4,3,2,1] := by
  have E : (staircase 10).colLen = (staircase 10).rowLen := by
    funext j
    rw [←rowLen_transpose,staircase_transpose]
  rw [←staircase_transpose 10,←true_columns,staircase_rowLen,E]
  simp only [show (staircase 10).rowLen = fun i => 10-i from funext (staircase_rowLen 10)]
  rfl

private theorem rows (r : ℕ) : (witness r).rowLens =
    (List.range (enlargedHeight 10 (r/2) (1+r%2) 0)).map (enlargedHeight 10 (r/2) (1+r%2)) := by
  have col (i : ℕ) : (witness r).colLen i = enlargedHeight 10 (r/2) (1+r%2) i := enlarged_colLen ..
  have self : (witness r).transpose = witness r := enlarged_self_transpose ..
  have first : (witness r).rowLen 0 = enlargedHeight 10 (r/2) (1+r%2) 0 := by
    rw [←self,rowLen_transpose,col]
  rw [←self,←true_columns,first,show (witness r).colLen = _ from funext col]


attribute [local irreducible] enlarged witness signedMultiplicity staircase in
private theorem restore {ν : YoungDiagram} (A : Both (staircase 10) ν) :
    Both (witness 4) (hAdd (columnShape [2,2,2,2]) ν) := by
  have atom := route_atom (n:=4) [2,2] [2,2] [2,2] true (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have S : rowsShape [10,9,8,7,6,5,4,3,2,1] = staircase 10 := by
    rw [←stair_rows,rowsShape_rowLens]
  rw [←S] at A
  have B := A.vertical atom
  rw [←rowsShape_append] at B
  let mid := [12,11,8,7,6,5,4,3,2,1]
  have F : ShortTurn ([10,9,8,7,6,5,4,3,2,1]++[2,2]) mid := by decide
  have C : Both (rowsShape mid) (hAdd ν (columnShape [2,2])) := by
    intro q
    rw [←source_turn (short_turn F)]
    exact (B q).source_transpose
  have D := C.vertical atom
  have P : (mid++[2,2]).Perm (witness 4).rowLens := by rw [rows]; decide +kernel
  have R : hAdd (hAdd ν (columnShape [2,2])) (columnShape [2,2]) =
      hAdd (columnShape [2,2,2,2]) ν := by
    apply eq_of_rows
    intro k
    simp only [hAdd_row,columnShape_rowLen,List.countP_cons,List.countP_nil]
    omega
  rwa [←rowsShape_append,rowsShape_perm P,rowsShape_rowLens,R] at D

theorem four_shift {μ : YoungDiagram} (size : μ.card = 63)
    (height : 5 ≤ μ.colLen 0) (width : 6 ≤ μ.rowLen 0)
    (extra : μ.rowLen 2+4 ≤ μ.rowLen 1) : Both (witness 4) μ := by
  let τ := columnShape [2,2,2,2]
  have E : τ.rowLen 0 = 4 := by simp [τ,columnShape_rowLen]
  have F : τ.rowLen 1 = 4 := by simp [τ,columnShape_rowLen]
  have G : τ.rowLen 2 = 0 := by simp [τ,columnShape_rowLen]
  have fit : GapFits τ μ := by
    have H : τ.colLen 0 ≤ 2 := by
      by_contra! h
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h)
      omega
    intro i hi
    have := μ.rowLen_anti 0 1 (by decide)
    rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
    · change μ.rowLen 1 + τ.rowLen 0 ≤ μ.rowLen 0 + τ.rowLen 1
      omega
    · change μ.rowLen 2 + τ.rowLen 1 ≤ μ.rowLen 1 + τ.rowLen 2
      omega
  obtain ⟨ν,eq,_⟩ := gap_split fit
  have mass : ν.card = (staircase 10).card := by
    rw [←eq,hAdd_card,show τ.card = 8 by unfold τ;rw [columnShape_card];rfl] at size
    rw [staircase_card]
    omega
  have req : ExteriorRequired ν := by
    have H := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 2 < μ.colLen 0))
    rw [←eq,hAdd_row,G] at H
    rw [←eq,hAdd_row,E] at width
    have T : 2 < ν.colLen 0 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 0 < ν.rowLen 2))
    unfold ExteriorRequired
    omega
  let r := canonicalTableau ν mass
  have P := (staircase_complete (m:=10) (by decide)).double_required ν r req
  rw [←eq]
  apply restore
  intro q
  exact Occurs.from_one (stairTableau 10) r (by cases q <;> first | exact P.1 | exact P.2)

#print axioms four_shift
end
end KiwiLean.S0047.FiniteCore.Radius
