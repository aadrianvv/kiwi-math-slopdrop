import KiwiLean.S0047.Middle27CompactRect21
import KiwiLean.S0047.FiniteShortNumerator
import KiwiLean.S0047.FiniteNearRow
import KiwiLean.S0047.SignedShapeSemigroup

/-! A non-hook degree-27 near-rectangle on the actual source: add the sign constituent of the (3,2,1) donor and the checked 21-box rectangle. -/
namespace KiwiLean.S0047.Middle27RectangularEdge
open YoungDiagram OAI.Saxl OAI.Saxl.Columns Shape FiniteAtlas26
noncomputable section

private theorem factor6 : SomeSign (rowsShape [3,2,1]) (columnShape [6]) := by
  let u : List ℕ := [3,2,1]
  let A := ofRowLens u (by decide : u.SortedGE)
  let M := columnShape [6]
  have au : A.rowLens = u := rowLens_ofRowLens_eq_self (by decide : ∀j∈u,0<j)
  have eqA : rowsShape [3,2,1]=A := by rw [←show A.rowLens=[3,2,1] from au,rowsShape_rowLens]
  have eqM (j : ℕ) : M.rowLen j = if j<6 then 1 else 0 := by
    change (columnShape [6]).rowLen j=_
    rw [columnShape_rowLen]
    by_cases h : j<6 <;> simp [h]
  have ht : M.colLen 0=6 := by
    have H (j : ℕ) := (YoungDiagram.mem_iff_lt_colLen (μ:=M) (i:=j) (j:=0)).symm
    have I (j : ℕ) := (YoungDiagram.mem_iff_lt_rowLen (μ:=M) (i:=j) (j:=0)).symm
    have L : 5<M.colLen 0 := (H 5).mpr ((I 5).mp (by rw [eqM];decide))
    have z : M.rowLen 6=0 := by rw [eqM]; decide
    have U : ¬6<M.colLen 0 := fun h=>by have hz:=(I 6).mpr ((H 6).mp h);rw [z] at hz;exact (Nat.lt_irrefl 0) hz
    omega
  have mv : M.rowLens=[1,1,1,1,1,1] := by
    unfold YoungDiagram.rowLens
    rw [ht]
    rw [show M.rowLen=(fun j=>if j<6 then 1 else 0) from funext eqM]
    decide +kernel
  let a := canonicalTableau A (by rw [←sum_rowLens_eq_card,au];decide : A.card=6)
  let t := canonicalTableau M (by rw [←sum_rowLens_eq_card,mv];decide : M.card=6)
  rw [eqA]
  refine ⟨true,Occurs.from_one a t ?_⟩
  apply signedMultiplicity_pos_of_rowNumerator a t true shorterEndpoint (shorter_genuine a)
    (shorter_genuine t)
  rw [au,mv,←short_numerator_eq]
  decide +kernel

/-- The non-rectangular 27-box shape in column notation is an honest
two-sign constituent, not just a conditional realization. -/
theorem twentyseven_rectangle_edge :
    Both (rowsShape [8,6,4,3,2,2,1,1]) (columnShape [7,7,7,6]) := by
  have H := Middle21Rectangle.rectangle.vertical factor6
  have P : ([8,6,4,2,1] ++ [3,2,1] : List ℕ).Perm [8,6,4,3,2,2,1,1] := by decide +kernel
  have h : hAdd (columnShape [7,7,7]) (columnShape [6]) = columnShape [7,7,7,6] := by
    apply eq_of_rows
    intro k
    rw [hAdd_row,columnShape_rowLen,columnShape_rowLen,columnShape_rowLen]
    by_cases a : k < 6 <;> by_cases b : k < 7 <;> simp [a,b]
  rw [←rowsShape_append,rowsShape_perm P,h] at H
  exact H

#print axioms twentyseven_rectangle_edge
end
end KiwiLean.S0047.Middle27RectangularEdge
