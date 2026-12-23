import KiwiLean.R412.SearchTerminalLimits
import KiwiLean.R412.SearchTerminalCutCosts
import KiwiLean.R412.SearchTerminalPowerCost

/-! Literal fixed expression trees for the actual terminal constants.
Their depth depends on no runtime dimension; each node charges both
children and the physical arithmetic, including rational division. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Adaptive
namespace ConstantCost
inductive Expr (A : Type) where
  | input : A→Expr A
  | lit : ℚ→Expr A
  | add : Expr A→Expr A→Expr A
  | mul : Expr A→Expr A→Expr A
  | div : Expr A→Expr A→Expr A
  | max : Expr A→Expr A→Expr A
variable {A : Type}
def eval (f : A→Fraction×ℕ) : Expr A→Fraction×ℕ
  | .input a=>f a
  | .lit q=>qConst q
  | .add a b=>qPlus (eval f a) (eval f b)
  | .mul a b=>qTimes (eval f a) (eval f b)
  | .div a b=>qDiv (eval f a) (eval f b)
  | .max a b=>qMax (eval f a) (eval f b)

def wireW (w : ℕ) := 6*w+8
def wireK (w k : ℕ) := 2*k+terminalCompareBill w+quotCap w+5
theorem wireGrow (w k : ℕ) : growW w≤wireW w∧growK w k≤wireK w k := by
  constructor
  · unfold wireW growW;omega
  · unfold wireK growK;omega
def limits (w k : ℕ) : Expr A→ℕ×ℕ
  | .input _=>(w,k)
  | .lit _=>(w,k)
  | .add a b | .mul a b | .div a b | .max a b=>
    let a:=limits w k a
    let b:=limits w k b
    let u:=Nat.max a.1 b.1
    let t:=Nat.max a.2 b.2
    (wireW u,wireK u t)

theorem bound_div {p q : Fraction×ℕ} {w k : ℕ}
    (hp : PaidBound w k p) (hq : PaidBound w k q) :
    PaidBound (wireW w) (wireK w k) (qDiv p q) := by
  have H:=quotQ_cost hp.1 hq.1
  refine ⟨H.1.trans (by unfold wireW;omega),?_⟩
  have P:=hp.2;have Q:=hq.2
  change p.2+q.2+(quotQ p.1 q.1).2+3≤_
  unfold wireK
  omega

def literalsBound (w k : ℕ) : Expr A→Prop
  | .input _=>True
  | .lit q=>PaidBound w k (qConst q)
  | .add a b | .mul a b | .div a b | .max a b=>literalsBound w k a∧literalsBound w k b

theorem eval_bounds (f : A→Fraction×ℕ) (w k : ℕ) (h : ∀ a,PaidBound w k (f a))
    (p : Expr A) (hlit : literalsBound w k p) :
    PaidBound (limits w k p).1 (limits w k p).2 (eval f p) := by
  induction p with
  | input a=>exact h a
  | lit q=>exact hlit
  | add a b ia ib=>
    let U:=Nat.max (limits w k a).1 (limits w k b).1
    let T:=Nat.max (limits w k a).2 (limits w k b).2
    have H : PaidBound U T (eval f a):=bound_weaken (ia hlit.1) (le_max_left ..) (le_max_left ..)
    have G : PaidBound U T (eval f b):=bound_weaken (ib hlit.2) (le_max_right ..) (le_max_right ..)
    exact bound_weaken (bound_add H G) (wireGrow U T).1 (wireGrow U T).2
  | mul a b ia ib=>
    let U:=Nat.max (limits w k a).1 (limits w k b).1
    let T:=Nat.max (limits w k a).2 (limits w k b).2
    have H : PaidBound U T (eval f a):=bound_weaken (ia hlit.1) (le_max_left ..) (le_max_left ..)
    have G : PaidBound U T (eval f b):=bound_weaken (ib hlit.2) (le_max_right ..) (le_max_right ..)
    exact bound_weaken (bound_times H G) (wireGrow U T).1 (wireGrow U T).2
  | div a b ia ib=>
    let U:=Nat.max (limits w k a).1 (limits w k b).1
    let T:=Nat.max (limits w k a).2 (limits w k b).2
    have H : PaidBound U T (eval f a):=bound_weaken (ia hlit.1) (le_max_left ..) (le_max_left ..)
    have G : PaidBound U T (eval f b):=bound_weaken (ib hlit.2) (le_max_right ..) (le_max_right ..)
    exact bound_div H G
  | max a b ia ib=>
    let U:=Nat.max (limits w k a).1 (limits w k b).1
    let T:=Nat.max (limits w k a).2 (limits w k b).2
    have H : PaidBound U T (eval f a):=bound_weaken (ia hlit.1) (le_max_left ..) (le_max_left ..)
    have G : PaidBound U T (eval f b):=bound_weaken (ib hlit.2) (le_max_right ..) (le_max_right ..)
    exact bound_weaken (bound_max H G) (wireGrow U T).1 (wireGrow U T).2

end ConstantCost
end KiwiLean.R412.BitWork
