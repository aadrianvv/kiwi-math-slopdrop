import KiwiLean.R412.SearchStaticLog
import KiwiLean.R412.WalkSampling
/-! Compute the accepted *or rejected* axis's actual interval count by
a bounded unary divider. Only primitive constructor scans are charged. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
def divLoop (b:ℕ) : ℕ→ℕ→ℕ×ℕ
  | 0,_=>(0,1)
  | f+1,a=>let q:=unaryLE b a
            if q.1 then let d:=unarySub a b;let z:=divLoop b f d.1
                        (z.1+1,q.2+d.2+z.2+5)
            else (0,q.2+3)
theorem divLoop_val (b f a:ℕ) (hb:0<b) (hf:a≤f) : (divLoop b f a).1=a/b := by
  induction f generalizing a with
  | zero=>
    have h:a=0:=by omega
    simp [h,divLoop]
  | succ f ih=>
    by_cases H:b≤a
    · simp only [divLoop,(unaryLE_val ..).1,H,decide_true,ite_true,(unarySub_val ..).1]
      rw [ih (a-b) (by omega),Nat.div_eq_sub_div hb H]
    · simp [divLoop,(unaryLE_val ..).1,H,Nat.div_eq_of_lt (lt_of_not_ge H)]
theorem divLoop_work (b f a:ℕ) : (divLoop b f a).2≤2*b+4+f*(4*b+8) := by
  induction f generalizing a with
  | zero=>simp [divLoop]
  | succ f ih=>
    have H:=(unaryLE_val b a).2;have D:=(unarySub_val a b).2;have K:=ih (unarySub a b).1
    rw [Nat.succ_mul f];cases E:(unaryLE b a).1 <;> simp only [divLoop,E,Bool.false_eq_true,ite_false,ite_true] <;> omega
def quotient (a:ℕ) : ℕ→ℕ×ℕ
  | 0=>(0,1)
  | b+1=>let q:=divLoop (b+1) a a;(q.1,q.2+2)
theorem quotient_val (a b:ℕ) : (quotient a b).1=a/b := by
  cases b with
  | zero=>simp [quotient]
  | succ b=>exact divLoop_val _ _ _ (Nat.succ_pos _) le_rfl
theorem quotient_work (a b:ℕ) : (quotient a b).2≤2*b+4+a*(4*b+8)+2 := by
  cases b with
  | zero=>simp [quotient]
  | succ b=>exact Nat.add_le_add_right (divLoop_work ..) _
def intervalQ (D n:ℕ) :=
  let v:=unaryMul D 32;let s:=quotient n v.1
  (max 1 s.1,v.2+s.2+3)
theorem intervalQ_val (D n:ℕ) : (intervalQ D n).1=ProjectionAxis.intervals D n := by
  simp only [intervalQ,quotient_val,(unaryMul_val ..).1,ProjectionAxis.intervals,Nat.mul_comm D 32]
def intervalTicks (D n:ℕ) := (1+32*(2*D+4))+(2*(32*D)+4+n*(4*(32*D)+8)+2)+3
theorem intervalQ_work (D n:ℕ) : (intervalQ D n).2 ≤ intervalTicks D n := by
  change (unaryMul D 32).2+(quotient n (unaryMul D 32).1).2+3≤_
  rw [(unaryMul_val ..).2,(unaryMul_val ..).1,Nat.mul_comm D 32]
  exact Nat.add_le_add_right (Nat.add_le_add_left (quotient_work ..) _) _
#print axioms intervalQ_val
#print axioms intervalQ_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
