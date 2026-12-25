import KiwiLean.S0047.FiniteNearRow
import KiwiLean.S0047.ColumnPacketFrequency
/-! Ordinary support for the residual row multiset in the fixed finite witness table.
The transpose is on the *source* only. No transpose symmetry of the target is used. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

theorem residual_two_rows (v:List ℕ) (positive:∀a∈v,0<a) (mass:0<v.sum)
    (bound:∀a∈v,2*(a*v.count a)≤v.sum+1) (j:ℕ) (fit:2*j≤v.sum):
    SomeSign (rowsShape v) (twoRow v.sum j):=by
  let C:=columnShape v
  let a:=canonicalTableau C (columnShape_card v)
  let t:=canonicalTableau (twoRow v.sum j) (twoRow_card fit)
  have H:=two_row_ordinary_of_packets mass a t (twoRow_height _ _) (fun k=>by
    let s:=k.val+1
    have B:2*(s*v.count s)≤v.sum+1:=by
      by_cases hv:s∈v
      · exact bound s hv
      · simp [List.count_eq_zero_of_not_mem hv]
    have E: v.count s=C.transpose.rowLens.count s:=(columnShape_rows_permutation v positive).count_eq s
    change s*C.transpose.rowLens.count s≤(twoRow v.sum j).rowLen 0
    rw [←E,twoRow_row];simp only [zero_lt_two,zero_lt_one,ite_true];omega)
  obtain ⟨p,hp⟩:=SomeSign.of_ordinary a t H
  exact ⟨p,hp.source_transpose⟩
#print axioms residual_two_rows
end
end KiwiLean.S0047.FiniteCore
