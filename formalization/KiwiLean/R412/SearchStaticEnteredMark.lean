import KiwiLean.R412.SearchStaticGateTests
/-! Read through coincidentally indexed ruler records using only the supplied
natural position. The range proof is erased; the operation really queries
this wire's site and charges its build and individual access. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
variable {X:Type} {m:ℕ}
abbrev AxisResult (X:Type) := (Σk,AxisWire X k)×ℕ
def enteredMark (a:AxisResult X) (same:a.1.1=m) (j:Fin (m+1)) : X×ℕ :=
  let i:Fin (a.1.1+1):=⟨j.val,j.isLt.trans_eq (congrArg (·+1) same.symm)⟩
  let v:=a.1.2.site i
  (v.1,a.2+v.2+4)
theorem enteredMark_read (a:AxisResult X) (same:a.1.1=m) (j:Fin (m+1))
    (point:ℕ→X) (read:∀i,(a.1.2.site i).1=point i.val) :
    (enteredMark a same j).1=point j.val :=
  read ⟨j.val,j.isLt.trans_eq (congrArg (·+1) same.symm)⟩
theorem enteredMark_fee (a:AxisResult X) (same:a.1.1=m) (j:Fin (m+1)) (v:ℕ)
    (pay:∀i,a.2+(a.1.2.site i).2+4≤v) : (enteredMark a same j).2≤v :=
  pay ⟨j.val,j.isLt.trans_eq (congrArg (·+1) same.symm)⟩
#print axioms enteredMark_read
#print axioms enteredMark_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
