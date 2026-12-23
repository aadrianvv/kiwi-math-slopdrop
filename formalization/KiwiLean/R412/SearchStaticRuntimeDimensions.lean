import KiwiLean.R412.SearchStaticSparseKernel
import KiwiLean.R412.SearchForestPegWords
/-! Bind the actual dense range, scale range and local ruler counts at
runtime. Equality proofs reinstate the static index types after these
numbers are measured; no card-of-finite-type computation is used to
enumerate a column in the numerical writer. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
open Adaptive BitWork ForestMeter
variable {X I E L:Type} {n:E→ℕ} {m N:ℕ}
def rowsAtSizes (degree:E→ℕ) (levels cols:ℕ) (ed:degree=n) (el:levels=N) (ec:cols=m)
    (p:Ports X I E L n) (a:Addr X I n N m) (K den len:Word) (scale:ℕ→Word×ℕ)
    (r:List (RawMatrix.Rows X I L n N m)) : List RawLine×ℕ := by
  subst n;subst N;subst m
  exact rawRows (n:=degree) (N:=levels) (m:=cols) p a K den len scale r
theorem rowsAtSizes_eq (degree:E→ℕ) (levels cols:ℕ) (ed:degree=n) (el:levels=N) (ec:cols=m)
    (p:Ports X I E L n) (a:Addr X I n N m) (K den len:Word) (scale:ℕ→Word×ℕ)
    (r:List (RawMatrix.Rows X I L n N m)) :
    rowsAtSizes degree levels cols ed el ec p a K den len scale r=rawRows p a K den len scale r := by
  subst n;subst N;subst m;rfl
def saveDegrees (w:ℕ) (as:List E) (get:E→ℕ×ℕ) :=
  let v:=wholeList (fun e=>let a:=get e;(a.1-1,a.2+a.1+w+4)) as
  (v.1,v.2+as.length+3)
def readDegree [DecidableEq E] (w:ℕ) (a:List (E×ℕ)) (e:E) :=
  let t:=pegRead 0 e a;(t.1,t.2*(w+2)+t.1+3)
theorem degreeActual [DecidableEq E] (w:ℕ) (as:List E) (get:E→ℕ×ℕ)
    (all:∀a,a∈as) (hit:∀e,(get e).1=n e+1) (e:E) :
    (readDegree w (saveDegrees w as get).1 e).1=n e := by
  simp only [readDegree,saveDegrees,wholeList_val,hit,Nat.add_sub_cancel]
  exact pegRead_on 0 n as e (all e)
theorem degreeFees [DecidableEq E] (w:ℕ) (as:List E) (get:E→ℕ×ℕ) (Q:∀e,(get e).1≤w ∧ (get e).2≤w)
    (all:∀e,e∈as) (e:E) :
    (saveDegrees w as get).2≤1+as.length*(w+w+w+4+4)+as.length+3 ∧
    (readDegree w (saveDegrees w as get).1 e).2≤(3*as.length+1)*(w+2)+w+3 := by
  let g:=fun e=>(get e).1-1
  let v:=saveDegrees w as get
  have P:v.1=as.map (fun x=>(x,g x)):=wholeList_val .. 
  have H (i:E): (get i).2+(get i).1+w+4≤w+w+w+4:=by have J:=Q i;omega
  constructor
  · exact Nat.add_le_add_right (Nat.add_le_add_right (wholeList_work _ as _ (fun i _=>H i)) as.length) 3
  · have C:=pegRead_work 0 e v.1;have A:(pegRead 0 e v.1).1=g e:=by rw [P];exact pegRead_on 0 g as e (all e)
    have S:v.1.length=as.length:=by rw [P,List.length_map]
    change (pegRead 0 e v.1).2*(w+2)+(pegRead 0 e v.1).1+3≤_
    rw [A];rw [S] at C
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ C) ((Nat.sub_le ..).trans (Q e).1)) 3
#print axioms degreeActual
#print axioms rowsAtSizes_eq
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
