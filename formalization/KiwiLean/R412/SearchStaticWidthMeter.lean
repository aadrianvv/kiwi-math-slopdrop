import KiwiLean.R412.SearchStaticSeedCalc
import KiwiLean.R412.SearchStaticTollAlgebra
/-! Compute the source-sized name-address allowance physically rather than
assuming the integer (n+2)^k is supplied. Only its exponent is fixed advice. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
def widthMeter (n k:ℕ) := let b:=unaryAdd n 2;let d:=unaryPow b.1 k;(d.1,b.2+d.2+k+4)
theorem widthMeter_val (n k:ℕ) : (widthMeter n k).1=(n+2)^k := by
  simp only [widthMeter,unaryPow_val,(unaryAdd_val ..).1]
theorem widthMeter_work (k:ℕ) : VisitGrowth id (fun n=>(widthMeter n k).2) := by
  have P:VisitGrowth id (fun n:ℕ=>(2*n+1)+(1+k*((n+2)^k*(2*(n+2)+4)+4))+k+4):=by meter_poly
  apply P.mono;intro n
  have H:=unaryPow_work (n+2) k ((n+2)^k) (fun j hj=>Nat.pow_le_pow_right (by omega) hj)
  simp only [widthMeter,(unaryAdd_val ..).1,(unaryAdd_val ..).2];omega
def useWidth {A:Type*} (n k:ℕ) (write:(d:ℕ)→d=(n+2)^k→A×ℕ) :=
  let u:=widthMeter n k;let v:=write u.1 (widthMeter_val n k);(v.1,u.2+v.2+3)
private theorem sameWidth {A:Type*} {expected:ℕ} (p:ℕ×ℕ) (eq:p.1=expected)
    (write:(d:ℕ)→d=expected→A×ℕ) :
    (let v:=write p.1 eq;(v.1,p.2+v.2+3))=(let v:=write expected rfl;(v.1,p.2+v.2+3)) := by
  cases eq;rfl
theorem useWidth_exact {A:Type*} (n k:ℕ) (write:(d:ℕ)→d=(n+2)^k→A×ℕ) :
    useWidth n k write=let v:=write ((n+2)^k) rfl;(v.1,(widthMeter n k).2+v.2+3) := by
  exact sameWidth (widthMeter n k) (widthMeter_val n k) write
#print axioms widthMeter_work
#print axioms useWidth_exact
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
