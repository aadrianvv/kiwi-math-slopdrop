import KiwiLean.R412.SearchMetadataSparseGuards
/-! Full finite price of the before/tie/pair tests; applies even when the
test returns false. Host-only loop bounds need no winning-route condition. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive StaticMeter ForestMeter
variable {h:ℕ} (b:Shape h) {X:Type}
def strictBill (d w c:ℕ):=c+c+(2*d+5)+(8*(w+d)+8)+5
def rigidBill (e d k w c u:ℕ):=u+(e*(strictBill d w c+strictBill d w c+3+7*k+9+3)+2)+2*k+5
theorem rigidRead_cost (es:List b.Cells) (r:b.Cells→b.Points (X:=X)→Half×ℕ) (tag:b.Points (X:=X)→b.Palette×ℕ)
    (d k w c u:ℕ) (R:∀e z,(r e z).1.cap≤w) (C:∀e z,(r e z).2≤c) (T:∀z,(tag z).2≤u)
    (e:b.Cells) (x:b.Points (X:=X)) (v:b.Nodes) :
    (b.rigidRead es r tag d k e x v).2≤rigidBill es.length d k w c u := by
  let col:=(tag x).1
  have P (f:b.Cells):(b.edgeRigid r d k e col x v f).2≤strictBill d w c+strictBill d w c+3+7*k+9 := by
    let y:b.Points (X:=X):=.inr (b.ownedEnd col f)
    have A:=(lessOffset_work d w c (r f x) (r f y) (R ..) (R ..) (C ..) (C ..))
    have Z:=(lessOffset_work d w c (r f y) (r f x) (R ..) (R ..) (C ..) (C ..))
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add A Z) _) _) 9
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (T x)
    (anyQ_work _ _ P es)) _) 5
theorem tiedRead_cost (vs:List b.Nodes) (es:List b.Cells) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (tag:b.Points (X:=X)→b.Palette×ℕ) (d k w c u:ℕ) (R:∀e z,(r e z).1.cap≤w)
    (C:∀e z,(r e z).2≤c) (T:∀z,(tag z).2≤u)
    (e:b.Cells) (x y:b.Points (X:=X)) :
    (b.tiedRead vs es r tag d k e x y).2≤vs.length*(rigidBill es.length d k w c u+
      rigidBill es.length d k w c u+3+3)+2 :=
  anyQ_work _ _ (fun v=>Nat.add_le_add_right (Nat.add_le_add (b.rigidRead_cost es r tag d k w c u R C T e x v)
    (b.rigidRead_cost es r tag d k w c u R C T e y v)) 3) vs
theorem orderRead_cost [DecidableEq X] (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (d k w c:ℕ) (R:∀e z,(r e z).1.cap≤w) (C:∀e z,(r e z).2≤c)
    (e:b.Cells) (x y:b.Points (X:=X)) :
    (b.orderRead r d k e x y).2≤strictBill d w c+2*k+5 :=
  Nat.add_le_add_right (Nat.add_le_add_right (lessOffset_work d w c _ _ (R ..) (R ..) (C ..) (C ..)) _) 5
theorem pairRead_cost (g:b.Points (X:=X)→b.Points (X:=X)→Bool×ℕ) (tag:b.Points (X:=X)→b.Palette×ℕ)
    (k u v:ℕ) (T:∀z,(tag z).2≤u) (G:∀x y,(g x y).2≤v) (e:b.Cells) (x y:b.Points (X:=X)):
    (b.pairRead g tag k e x y).2≤v+u+u+4*k+7 :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (G x y) (T x)) (T y)) _) 7
#print axioms tiedRead_cost
#print axioms orderRead_cost
end KiwiLean.R412.Routing.Diagram.Search.Shape
