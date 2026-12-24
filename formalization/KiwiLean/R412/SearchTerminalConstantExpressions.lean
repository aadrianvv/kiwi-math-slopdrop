import KiwiLean.R412.SearchTerminalConstantCost

/-! Literal expression tree for the physical terminal arithmetic.
Each fixed tree can be bounded once, as a polynomial of input widths
and read costs; variable dyadic radius is handled separately. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork.ConstantCost
abbrev Tree := Expr (Fin 8)
def pwr (q : Tree) : ℕ→Tree
  | 0=>.lit 1
  | n+1=>.mul (pwr q n) q
def scale (M b : Tree) : Tree :=
  .mul (pwr (.mul (.lit 100000000) M) 12) (.mul (.mul (.lit 24000000000000) (pwr M 3)) (pwr b 3))
def bump (M b : Tree) : Tree :=
  let α:=Expr.div (.lit 1) (.mul (.lit 100) M)
  let θ:=Expr.div (.div α (.mul (.lit 100000) b)) (.mul (.mul (.lit 1000) (pwr b 2)) M)
  .max (.div (.mul (.mul (pwr M 5) (.lit 600)) (pwr (.mul (.lit 100000000) M) 12)) θ)
    (.mul (.mul (pwr M 2) (.lit 4)) (scale M b))
def density (M N edges b Δ : Tree) : Tree :=
  let ε:=Expr.div (.div (.div (.lit 1) (.mul (.lit 100) M)) (.mul (.lit 100000) b)) (.mul (.lit 10) b)
  let c:=Expr.mul (.lit 1000000) Δ
  let z:=Expr.mul edges (.lit 2)
  let p:=Expr.mul z (.div (.mul (.mul (.lit 18000000) c) b) ε)
  let w:=Expr.mul (.mul (.add N (.lit 1)) z) (.div (.lit 200) ε)
  let t:=Expr.add (.mul (.mul (.lit 2) c) b) (.mul (.lit 200) Δ)
  .add w (.mul t (.max (.mul (.lit 20) (scale M b)) (.mul (.add N (.lit 1)) (.add p (bump M b)))))
def separation (M b Δ : Tree) : Tree :=
  .mul (.mul (.lit 100) (pwr b 2)) (.add (.lit 1) (.mul (.mul (.lit 10) (.mul (.lit 1000000) Δ)) M))
def widthScale (M b Δ amp : Tree) : Tree :=
  .mul (.mul (.mul (.lit 10) (pwr b 2)) amp) (.mul (.mul (.lit 10) (.mul (.lit 1000000) Δ)) M)
def M : Tree:=.input 0
def N : Tree:=.input 1
def e : Tree:=.input 2
def l : Tree:=.input 3
def b : Tree:=.input 4
def Δ : Tree:=.input 5
def K : Tree:=.input 6
def depth : Tree:=.input 7
def C : Tree:=separation M b Δ
def B : Tree:=.mul (density M N e b Δ) K
def L : Tree:=.mul (.mul (.lit 4) depth) (.mul (.add (.lit 1) (.mul (.mul (.lit 80) (.mul M C)) l)) B)

theorem pwr_eval (f : Fin 8→Fraction×ℕ) (q : Tree) (n : ℕ) :
    eval f (pwr q n)=qPow (eval f q) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [pwr,eval,qPow,ih]

theorem scale_eval (f : Fin 8→Fraction×ℕ) (u v : Tree) :
    eval f (scale u v)=terminalScalePrice (eval f u) (eval f v) := by
  simp [scale,eval,pwr_eval,terminalScalePrice]

theorem bump_eval (f : Fin 8→Fraction×ℕ) (u v : Tree) :
    eval f (bump u v)=terminalBumpPrice (eval f u) (eval f v) := by
  simp [bump,eval,pwr_eval,scale_eval,terminalBumpPrice]

theorem density_eval (f : Fin 8→Fraction×ℕ) (u v z b Δ : Tree) :
    eval f (density u v z b Δ)=terminalDensity (eval f u) (eval f v) (eval f z) (eval f b) (eval f Δ) := by
  simp [density,eval,scale_eval,bump_eval,terminalDensity]

theorem separation_eval (f : Fin 8→Fraction×ℕ) (u v z : Tree) :
    eval f (separation u v z)=terminalSeparation (eval f v) (eval f z) (eval f u) := by
  simp [separation,eval,pwr_eval,terminalSeparation,terminalAmpScale]

def inWords (M N e l tests points extra : ℕ) (b Δ K : Fraction×ℕ) : Fin 8→Fraction×ℕ :=
  ![qNat M,qNat N,qNat e,qNat l,b,Δ,K,intTape ((floorLogPlus (2*tests*points)).1+extra,(floorLogPlus (2*tests*points)).2+extra+2)]

theorem eval_exact (M N e l tests points extra : ℕ) (b Δ K : Fraction×ℕ) :
    eval (inWords M N e l tests points extra b Δ K) C=terminalSeparation b Δ (qNat M) ∧
    eval (inWords M N e l tests points extra b Δ K) B=qTimes (terminalDensity (qNat M) (qNat N) (qNat e) b Δ) K ∧
    eval (inWords M N e l tests points extra b Δ K) L=terminalLimit M N e l tests points extra b Δ K := by
  constructor
  · rw [C,separation_eval];rfl
  constructor
  · unfold B
    change qTimes (eval _ (density ConstantCost.M ConstantCost.N ConstantCost.e ConstantCost.b ConstantCost.Δ)) _=_
    rw [density_eval]
    rfl
  · unfold L
    simp only [eval]
    rw [show eval (inWords M N e l tests points extra b Δ K) C=terminalSeparation b Δ (qNat M) by rw [C,separation_eval];rfl]
    rw [show eval (inWords M N e l tests points extra b Δ K) B=qTimes (terminalDensity (qNat M) (qNat N) (qNat e) b Δ) K by
      unfold B;change qTimes (eval _ (density ConstantCost.M ConstantCost.N ConstantCost.e ConstantCost.b ConstantCost.Δ)) _=_
      rw [density_eval];rfl]
    rfl

#print axioms eval_exact
end KiwiLean.R412.BitWork.ConstantCost

namespace KiwiLean.R412.BitWork.ConstantCost
open Adaptive
set_option autoImplicit false
set_option maxHeartbeats 600000
theorem literalBound (q : ℚ) (w k : ℕ) (hw : 64≤w) (hk : 1≤k) (hq : Within 64 q) :
    PaidBound w k (qConst q) :=
  ⟨(bitsOf_width hq).trans hw,hk⟩
theorem literals_mono {A : Type} (p : Expr A) (w k : ℕ) (hw : 64≤w) (hk : 1≤k)
    (h : literalsBound 64 1 p) : literalsBound w k p := by
  induction p with
  | input a=>trivial
  | lit q=>exact bound_weaken h hw hk
  | add a b ia ib | mul a b ia ib | div a b ia ib | max a b ia ib=>exact ⟨ia h.1,ib h.2⟩
theorem C_literals : literalsBound 64 1 C := by
  simp only [C,separation,M,b,Δ,pwr,literalsBound]
  repeat' first | exact True.intro | apply And.intro | exact bitsOf_width (by norm_num [Within]) | decide
theorem B_literals : literalsBound 64 1 B := by
  simp only [B,density,bump,scale,M,N,e,b,Δ,K,pwr,literalsBound]
  repeat' first | exact True.intro | apply And.intro | exact bitsOf_width (by norm_num [Within]) | decide
theorem L_literals : literalsBound 64 1 L := by
  unfold L
  simp only [literalsBound,depth,l,M]
  repeat' first | exact C_literals | exact B_literals | exact True.intro | apply And.intro | exact bitsOf_width (by norm_num [Within]) | decide

#print axioms C_literals
#print axioms B_literals
#print axioms L_literals
end KiwiLean.R412.BitWork.ConstantCost
