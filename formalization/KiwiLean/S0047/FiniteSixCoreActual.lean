import KiwiLean.S0047.FiniteSixCoreSeed
import KiwiLean.S0047.FiniteSixCorePackets
import KiwiLean.S0047.FiniteSixCoreTable
/-! All two-row targets that require both signs, across 44 of the 55
prescribed sources, including continuously degrees 27–64. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

theorem six_two_row_actual (i:Fin 55) (I:sixIndex i) (j:ℕ) (lo:3≤j) (hi:2*j≤ i.val+10):
    Both (finiteSource i) (twoRow (i.val+10) j):=by
  let rows:=finiteSourceRows i;let v:=sixRemainder rows
  obtain ⟨perm,mass,sz,data⟩:=six_table i I
  change ([3,2,1]++v).Perm rows at perm
  change 0<v.sum at mass
  change v.sum+6=i.val+10 at sz
  change ∀s∈v,0<s ∧ 2*(s*v.count s)≤v.sum+1 at data
  have pos:∀j:Fin 55,∀k∈finiteSourceRows j,0<k:=by decide
  have eq:(finiteSource i).rowLens=rows:=rowLens_ofRowLens_eq_self (pos i)
  have S:finiteSource i=vAdd (rowsShape [3,2,1]) (rowsShape v):=calc
    finiteSource i=rowsShape rows:=by rw [←eq,rowsShape_rowLens]
    _=rowsShape ([3,2,1]++v):=(rowsShape_perm perm).symm
    _=_:=rowsShape_append _ _
  have fit:2*(j-3)≤v.sum:=by omega
  have G:=six_both.vertical (residual_two_rows v (fun a h=>(data a h).1) mass (fun a h=>(data a h).2) (j-3) fit)
  rw [←S,twoRow_hAdd (by decide:2*3≤6) fit,show 6+v.sum=i.val+10 by omega,show 3+(j-3)=j by omega] at G
  exact G
#print axioms six_two_row_actual
end
end KiwiLean.S0047.FiniteCore
