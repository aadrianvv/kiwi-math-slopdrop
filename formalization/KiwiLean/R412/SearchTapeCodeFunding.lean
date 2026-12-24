import KiwiLean.R412.SearchTapeCodeKeeps
/-! Paid costs for a single concrete code experiment. A callback is charged only on the exact retained clock/paint that invokes it. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 150000
noncomputable section
namespace KiwiLean.R412.BitWork
open Adaptive Routing PrivateGrid
variable {V Y E:Type} {H:Diagram Y E}
variable (C:Code V H) (cart:ClockCart C.X C.I C.m) (dev:ReportDevice C.X C.I C.E C.L C.N C.m C.n)
    (xs:List C.X) (es:List C.E) (word:Word) (raw:List RawLine)
set_option quotPrecheck false
local notation "M" => 4096*C.j
local notation "S" => codeSheet C xs es word
local notation "G" => cart.attempt (m:=C.m) (N:=C.N) (l:=C.l) (t:=2*(C.l+4)) (T:=C.steps) C.positive C.bits (namedCut C) raw S
local notation "draw" => (fun j v i x => (S).paintWord cart.eq (j,v,i,x))
def codeFunding (gateway report paint:ℕ):Prop :=
  (G).2≤gateway ∧ ∀(q:ActiveRecord (TapeStage C.X M) C.m),(G).1=some (some q) →
    ∀(st:TapeStage C.X M),q.2=some st →
      let r:=dev.reportSheet M C.l q.1 st
      let pp:=checkedPaint C.positive cart.xs cart.root cart.eq (cart.tag M) draw (r.1.distance dev.eq)
      r.2≤report ∧ pp.2≤paint

theorem paidCodeWork (send:Sender C.X C.E (DiskFrame×Fraction) M C.l)
    (gateway report paint last:ℕ) (fund:codeFunding C cart dev xs es word raw gateway report paint)
    (final:codeKeeps C cart dev xs es word raw send last):
    (namedAttempt C cart dev xs es word raw send).2≤gateway+(report+(paint+last+4)+4)+4:=by
  let next:=fun v:ActiveRecord (TapeStage C.X M) C.m=>
    dev.post C.positive cart.xs cart.root cart.eq (cart.tag M) draw v send
  have P (q) (live:(G).1=some (some q)):(next q).2≤report+(paint+last+4)+4:=by
    apply dev.post_fee
    intro st saved
    have pay:=fund.2 q live st saved
    exact ⟨pay.1,pay.2,final q live st saved⟩
  exact (chainWire_fee G next (report+(paint+last+4)+4) P).trans
    (Nat.add_le_add_right (Nat.add_le_add_right fund.1 _) 4)
#print axioms paidCodeWork
end KiwiLean.R412.BitWork
