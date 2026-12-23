import KiwiLean.R412.SearchTerminalChartUniformCost
import KiwiLean.R412.SearchMetadataDrawing

/-! Uniform cost of the sealed physical FormBox. Each actual source
edge/side list has a host-bounded length; these bounds come from the
original emitted dense frozen cells, not from assumptions about a
successfully accepted geometric guess. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation.Exact Routing.Diagram.Search.StaticMeter Routing.Diagram.Search.ForestMeter
variable {e v f j cap : ℕ} {B : Type}

def frozenCellBill (v f j : ℕ) := 3*(f*v)+6*(3*f+1)+(3*j+1)+3

theorem frozenCellCharges (a : PanelForms.SafeForm (Fin e) v f j) :
    let box:=sealForm a
    let s:=box.2.2.2
    box.1≤v ∧ box.2.1≤f ∧ box.2.2.1≤j ∧
    (∀ i,(cellBase s i).2≤frozenCellBill v f j) ∧
    (∀ i,(cellBack s i).2≤frozenCellBill v f j) ∧
    (∀ i,(cellFront s i).2≤frozenCellBill v f j) ∧
    (∀ i,(cellReverse s i).2≤frozenCellBill v f j) ∧
    3*s.side.length+1≤frozenCellBill v f j := by
  let box:=sealForm a
  let s:=box.2.2.2
  have Bv : box.1≤v:=Nat.le_of_lt_succ a.val.1.isLt
  have Bf : box.2.1≤f:=Nat.le_of_lt_succ a.val.2.1.isLt
  have Bj : box.2.2.1≤j:=Nat.le_of_lt_succ a.val.2.2.1.isLt
  have H (i : Fin box.2.1): (cellBase s i).2≤3*box.2.1+1 := by
    change (pegRead s.firstEdge i s.base).2≤_
    have H:=pegRead_work s.firstEdge i s.base
    have L:s.base.length=box.2.1:=by
      change (rows1 _).length=_
      simp [rows1,box,sealForm]
    rw [L] at H;exact H
  have back (i : Fin box.2.1) : (cellBack s i).2≤3*box.2.1+1:=by
    change (pegRead false i s.back).2≤_
    have H:=pegRead_work false i s.back
    have L:s.back.length=box.2.1:=by change (rows1 _).length=_;simp [rows1,box,sealForm]
    rw [L] at H;exact H
  have front (i : Fin box.2.1) : (cellFront s i).2≤3*box.2.1+1:=by
    change (pegRead false i s.front).2≤_
    have H:=pegRead_work false i s.front
    have L:s.front.length=box.2.1:=by change (rows1 _).length=_;simp [rows1,box,sealForm]
    rw [L] at H;exact H
  have rev (i : Fin box.2.1) : (cellReverse s i).2≤3*box.2.1+1:=by
    change (pegRead false i s.reverse).2≤_
    have H:=pegRead_work false i s.reverse
    have L:s.reverse.length=box.2.1:=by change (rows1 _).length=_;simp [rows1,box,sealForm]
    rw [L] at H;exact H
  have SL : s.side.length=box.2.1*box.1:=by
    change (rows1 _).length=_
    simp [rows1,Fintype.card_prod,box,sealForm]
  have F : 3*box.2.1+1≤frozenCellBill v f j:=by unfold frozenCellBill;omega
  have S : 3*s.side.length+1≤frozenCellBill v f j:=by
    rw [SL]
    have H:=Nat.mul_le_mul Bf Bv
    unfold frozenCellBill
    omega
  exact ⟨Bv,Bf,Bj,fun i=>(H i).trans F,fun i=>(back i).trans F,fun i=>(front i).trans F,
    fun i=>(rev i).trans F,S⟩

#print axioms frozenCellCharges
end KiwiLean.R412.BitWork
