import KiwiLean.R412.SearchTapeFields
import KiwiLean.R412.SearchTapeFormulaGrowth
import KiwiLean.R412.RationalScales
import KiwiLean.R412.ColorTape

/-! The cutoff cap includes the twelfth power of a fixed integer multiple
of the duplication number. This is a fixed straight-line circuit (not a
loop proportional to a binary numerical value). Divisions are total, so
the same readout holds on a malformed LP proposal. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
namespace CellExpr
variable {α:Type}
def fixedPower (p:CellExpr α):ℕ→CellExpr α
  | 0=>1
  | j+1=>fixedPower p j*p
theorem fixedPower_mean (p:CellExpr α) (j:ℕ) (u:α→ℚ) : (fixedPower p j).mean u=(p.mean u)^j := by
  induction j with
  | zero=>change (1:ℚ)=(p.mean u)^0;rw [pow_zero]
  | succ j ih=>change (fixedPower p j).mean u*p.mean u=_;rw [ih,pow_succ]
end CellExpr

namespace Form
open Bump Bump.Exact
inductive ClockField | alpha | width | small | theta | cap | inner deriving DecidableEq
private def atom (v:PanelSlot):E:=CellExpr.arg v
def alphaTape:E := 1/(100*atom .dup)
def lamTape:E := alphaTape/(100000*atom .b)
def thetaTape:E := lamTape/(1000*((atom .b)*(atom .b))*atom .dup)
def scaleVTape:E := atom .scale*lamTape/(1000*((atom .b)*(atom .b)))
def clockFlow : ClockField→E
  | .alpha=>alphaTape
  | .width=>scaleVTape
  | .small=>scaleVTape/(100*atom .dup)
  | .theta=>thetaTape
  | .cap=>100*(atom .K*(100000000*atom .dup).fixedPower 12)/thetaTape
  | .inner=>alphaTape/2

def clockValue {X I:Type} {M N m:ℕ} (Q:Kit X I M N m) (h:ℕ):ClockField→ℚ
  | .alpha=>Kit.α M | .width=>Q.v h | .small=>Q.u h | .theta=>Q.θ | .cap=>Q.cap | .inner=>Kit.α M/2

theorem clockFlow_read {X I:Type} {M N m:ℕ} (Q:Kit X I M N m) (h:ℕ)
    (u:PanelSlot→ℚ) (dup:u .dup=M) (b:u .b=Q.b) (k:u .K=Q.K) (s:u .scale=Q.s h) (i:ClockField) :
    (clockFlow i).mean u=clockValue Q h i := by
  have a:alphaTape.mean u=Kit.α M := by change 1/(100*u .dup)=_;rw [dup];rfl
  have l:lamTape.mean u=Q.lamQ:=by change alphaTape.mean u/(100000*u .b)=_;rw [a,b];rfl
  have t:thetaTape.mean u=Q.θ:=by change lamTape.mean u/(1000*(u .b*u .b)*u .dup)=_;rw [l,b,dup,←pow_two];rfl
  have v:scaleVTape.mean u=Q.v h:=by change u .scale*lamTape.mean u/(1000*(u .b*u .b))=_;rw [s,l,b,←pow_two];rfl
  cases i with
  | alpha=>exact a
  | width=>exact v
  | small=>change scaleVTape.mean u/(100*u .dup)=_;rw [v,dup];rfl
  | theta=>exact t
  | cap=>
    change 100*(u .K*((100000000*atom .dup).fixedPower 12).mean u)/thetaTape.mean u=_
    rw [k,t,CellExpr.fixedPower_mean];change 100*(Q.K*(100000000*u .dup)^12)/Q.θ=_
    rw [dup];rfl
  | inner=>change alphaTape.mean u/2=_;rw [a];rfl

theorem clockFlow_wire {X I:Type} {M N m:ℕ} (Q:Kit X I M N m) (h:ℕ) (q:PanelSlot→Fraction×ℕ)
    (u:PanelSlot→ℚ) (dup:u .dup=M) (b:u .b=Q.b) (k:u .K=Q.K) (s:u .scale=Q.s h)
    (w c:ℕ) (F:∀j,(q j).1.valid ∧ (q j).1.read=u j ∧ (q j).1.width≤w ∧ (q j).2≤c) (i:ClockField) :
    let a:=(clockFlow i).run q;let B:=(clockFlow i).limits w c
    a.1.valid ∧ a.1.read=clockValue Q h i ∧ a.1.width≤B.1 ∧ a.2≤B.2 := by
  have U:=CellExpr.run_spec (clockFlow i) q u w c F
  exact ⟨U.1,U.2.1.trans (clockFlow_read Q h u dup b k s i),U.2.2⟩

#print axioms clockFlow_wire
end Form
end KiwiLean.R412.BitWork
