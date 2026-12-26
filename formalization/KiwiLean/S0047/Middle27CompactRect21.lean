import KiwiLean.S0047.Middle21RawSemantic
import KiwiLean.S0047.FiniteNearRow
import KiwiLean.S0047.SignedShapeSemigroup

/-! Exact compact donor for the degree-27 induction, in a fresh namespace. -/
namespace KiwiLean.S0047.Middle21Rectangle
open YoungDiagram OAI.Saxl OAI.Saxl.Columns Shape FiniteAtlas26
noncomputable section

theorem rectangle : Both (rowsShape [8,6,4,2,1]) (columnShape [7,7,7]) := by
  let u := NativePair21.u
  let A := ofRowLens u (by decide : u.SortedGE)
  let M := columnShape [7,7,7]
  have au : A.rowLens = u := rowLens_ofRowLens_eq_self (by decide : ∀j∈u,0<j)
  have eqA : rowsShape [8,6,4,2,1]=A := by rw [←show A.rowLens=[8,6,4,2,1] from au,rowsShape_rowLens]
  have eqM (j : ℕ) : M.rowLen j = if j<7 then 3 else 0 := by
    change (columnShape [7,7,7]).rowLen j=_
    rw [columnShape_rowLen]
    by_cases h : j<7 <;> simp [h]
  have ht : M.colLen 0=7 := by
    have H (j : ℕ) := (YoungDiagram.mem_iff_lt_colLen (μ:=M) (i:=j) (j:=0)).symm
    have I (j : ℕ) := (YoungDiagram.mem_iff_lt_rowLen (μ:=M) (i:=j) (j:=0)).symm
    have L : 6<M.colLen 0 := (H 6).mpr ((I 6).mp (by rw [eqM];decide))
    have z : M.rowLen 7=0 := by rw [eqM]; decide
    have U : ¬7<M.colLen 0 := fun h=>by have hz:=(I 7).mpr ((H 7).mp h);rw [z] at hz;exact (Nat.lt_irrefl 0) hz
    omega
  have mv : M.rowLens=[3,3,3,3,3,3,3] := by
    unfold YoungDiagram.rowLens
    rw [ht]
    rw [show M.rowLen=(fun j=>if j<7 then 3 else 0) from funext eqM]
    decide +kernel
  let a := canonicalTableau A (by rw [←sum_rowLens_eq_card,au];decide : A.card=21)
  let t := canonicalTableau M (by rw [←sum_rowLens_eq_card,mv];decide : M.card=21)
  rw [eqA]
  intro q
  exact Occurs.from_one a t (true_rectangle_two_signs a t au mv q)

#print axioms rectangle
end
end KiwiLean.S0047.Middle21Rectangle
