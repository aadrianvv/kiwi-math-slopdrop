import KiwiLean.S0047.FiniteTwoRowStrip
/-! Full two-row split support at the single prescribed source for degrees
15 through 64, including positive symmetric and zero exterior multiplicity on the three near-row partitions. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
private theorem table_packets:∀(i:Fin 55),∀s∈finiteSourceRows i,
    0<s ∧ 2*(s*(finiteSourceRows i).count s)≤(finiteSourceRows i).sum+1:=by decide +kernel

private theorem source_rows (i:Fin 55):(finiteSource i).rowLens=finiteSourceRows i:=
  rowLens_ofRowLens_eq_self (fun k h=>(table_packets i k h).1)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
set_option maxHeartbeats 1600000 in
theorem finite_two_row_actual (i:Fin 55) (low:15≤ i.val+10) (a:Tableau (i.val+10) (finiteSource i))
    {μ:YoungDiagram} (t:Tableau (i.val+10) μ) (hr:μ.colLen 0≤2):
    0<signedMultiplicity a t true ∧ (0<signedMultiplicity a t false ↔ 3≤μ.rowLen 1):=by
  let n:=i.val+10
  have E:(finiteSource i).rowLens=finiteSourceRows i:=source_rows i
  have size:μ.card=n:=by simpa using (Fintype.card_congr t).symm
  have sl:(finiteSourceRows i).sum=n:=by rw [←E,sum_rowLens_eq_card,finiteSource_card]
  have target:μ=twoRow n (μ.rowLen 1):=(twoRow_shape hr).trans (congrArg (fun z=>twoRow z (μ.rowLen 1)) size)
  have S:=rowPrefix_eq_card μ hr
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at S
  have D:=μ.rowLen_anti 0 1 (by decide)
  have fit:2*μ.rowLen 1≤n:=by omega
  by_cases hj:3≤μ.rowLen 1
  · have z:=finite_two_rows_from_fifteen i low (μ.rowLen 1) hj fit
    rw [←target] at z
    exact ⟨(z true).2 n a t,⟨fun _=>hj,fun _=>(z false).2 n a t⟩⟩
  have nz:μ.colLen 0≠0:=by
    intro h;have Z:=rowPrefix_eq_card μ (k:=0) (by omega)
    simp only [rowPrefix,Finset.sum_range_zero] at Z;dsimp [n] at size;omega
  have some:=residual_two_rows (finiteSourceRows i) (fun k h=>(table_packets i k h).1)
    (by omega) (fun k h=>(table_packets i k h).2) (μ.rowLen 1) (by omega)
  rw [sl,←E,rowsShape_rowLens,←target] at some
  obtain ⟨p,hp⟩:=some
  have pos:=hp.2 n a t
  have no:=exterior_near_rows_eq_zero (by dsimp [n];omega:0<n) a t
    (show μ.colLen 0=1 ∨ μ.colLen 0=2 ∧ μ.rowLen 1≤2 by omega)
  have nfalse:¬0<signedMultiplicity a t false:=by omega
  cases p <;> first | exact ⟨pos,iff_of_false nfalse hj⟩ | exact False.elim (nfalse pos)
#print axioms finite_two_row_actual
end
end KiwiLean.S0047.FiniteCore
