import KiwiLean.R412.SearchStaticRuntimeDimensions
/-! Read the actual stored site counts and level counter, followed by every
LP row. Keep the bit-level implementation independent of the dependent
combinatorial presentation of one particular chart. -/
set_option autoImplicit false
set_option maxHeartbeats 85000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
open BitWork ForestMeter Adaptive
variable {X I E L:Type} {n:E→ℕ} {m N:ℕ} [DecidableEq E]
variable (d:ℕ) (es:List E) (get:E→ℕ×ℕ) (full:∀e,e∈es) (hits:∀e,(get e).1=n e+1)
    (level:ℕ×ℕ) (hlevel:level.1=N+1) (cols:ℕ) (hcols:cols=m)
    (p:Ports X I E L n) (addr:Addr X I n N m) (K den len:Word) (scale:ℕ→Word×ℕ)
    (rows:List (RawMatrix.Rows X I L n N m))
def enteredRows : List RawLine×ℕ :=
  let saved:=saveDegrees d es get
  let f:=fun e=>(readDegree d saved.1 e).1
  let eq:f=n:=funext (degreeActual d es get full hits)
  let last:level.1-1=N:=(congrArg (·-1) hlevel).trans (Nat.add_sub_cancel N 1)
  let output:=rowsAtSizes f (level.1-1) cols eq last hcols p addr K den len scale rows
  (output.1,saved.2+level.2+level.1+cols+output.2*((3*es.length+1)*(d+2)+d+4)+8)
theorem enteredRows_val :
    (enteredRows d es get full hits level hlevel cols hcols p addr K den len scale rows).1=
      (rawRows p addr K den len scale rows).1 := by
  simp only [enteredRows,rowsAtSizes_eq]
omit [DecidableEq E] in
private theorem enterDegree_fee (caps:∀e,(get e).1≤d ∧ (get e).2≤d) :
    (saveDegrees d es get).2≤1+es.length*(d+d+d+4+4)+es.length+3 := by
  have H (e:E) (_:e∈es) : (get e).2+(get e).1+d+4≤d+d+d+4 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (caps e).2 (caps e).1) d) 4
  exact Nat.add_le_add_right (Nat.add_le_add_right (wholeList_work (fun e:E=>((get e).1-1,(get e).2+(get e).1+d+4)) es _ H) es.length) 3
theorem enteredRows_fee (caps:∀e,(get e).1≤d ∧ (get e).2≤d) (cap:level.1≤d ∧ level.2≤d)
    (W:ℕ) (limit:(rawRows p addr K den len scale rows).2≤W) :
    (enteredRows d es get full hits level hlevel cols hcols p addr K den len scale rows).2≤
      (1+es.length*(d+d+d+4+4)+es.length+3)+d+d+cols+W*((3*es.length+1)*(d+2)+d+4)+8 := by
  simp only [enteredRows,rowsAtSizes_eq]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (enterDegree_fee d es get caps) cap.2) cap.1) cols)
    (Nat.mul_le_mul_right _ limit)) 8
#print axioms enteredRows_val
#print axioms enteredRows_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter

