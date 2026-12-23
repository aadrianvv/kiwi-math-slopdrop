import KiwiLean.R412.SearchTapeAddress

/-! Address a real list cell by walking its spine, including the cost of
carrying the decreasing ordinal. The returned reference can be reused
without copying its immutable, possibly heterogeneous payload. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
variable {α:Type*}
def readRecord : (l:List α)→Fin l.length→α×ℕ
  | [],i=>i.elim0
  | a::_,⟨0,_⟩=>(a,3)
  | _::r,⟨j+1,h⟩=>let t:=readRecord r ⟨j,Nat.lt_of_succ_lt_succ h⟩;(t.1,t.2+2*(j+1)+4)
theorem readRecord_val (l:List α) (i:Fin l.length):(readRecord l i).1=l[i]:=by
  induction l with
  | nil=>exact Fin.elim0 i
  | cons a r ih=>
    cases i using Fin.cases with
    | zero=>rfl
    | succ i=>exact ih i
def refBill (s:ℕ):=3+s*(2*s+4)
theorem readRecord_fee (l:List α) (i:Fin l.length):(readRecord l i).2≤refBill l.length:=by
  induction l with
  | nil=>exact Fin.elim0 i
  | cons a r ih=>
    cases i using Fin.cases with
    | zero=>change 3≤3+_;exact Nat.le_add_right ..
    | succ i=>
      change (readRecord r i).2+2*(i.val+1)+4≤refBill (r.length+1)
      have I:=i.isLt
      have A:2*(i.val+1)+4≤2*(r.length+1)+4:=by omega
      have B:=Nat.add_le_add (ih i) A
      calc _ = (readRecord r i).2+(2*(i.val+1)+4):=by omega
           _ ≤ refBill r.length+(2*(r.length+1)+4):=B
           _ ≤ refBill (r.length+1):=by
             unfold refBill
             have M:=Nat.mul_le_mul_left r.length (show 2*r.length+4≤2*(r.length+1)+4 by omega)
             calc _ ≤ (3+r.length*(2*(r.length+1)+4))+(2*(r.length+1)+4) :=
                     Nat.add_le_add_right (Nat.add_le_add_left M 3) _
                  _ = _ := by simp only [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
#print axioms readRecord_val
#print axioms readRecord_fee
end KiwiLean.R412.BitWork
