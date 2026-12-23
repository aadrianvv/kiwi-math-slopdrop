import KiwiLean.R412.SearchStaticRhsBits
import KiwiLean.R412.SearchFractionWords
/-! Raw physical word wire accepted by the optimizer. Its positive
(nonnecessarily reduced) denominator is literal. Reducing the copied record
is a separate charged step, not an assumption of canonicality. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork
def WireQ.fraction (q:WireQ) : Fraction:=⟨q.top,q.den⟩
theorem WireQ.fraction_read (q:WireQ) : q.fraction.read=q.read := by
  change mkRat q.top.read (value q.den)=_
  rw [Rat.mkRat_eq_divInt,Rat.divInt_eq_div];simp [WireQ.read]
theorem WireQ.fraction_valid (q:WireQ) : q.fraction.valid↔q.valid := Iff.rfl
theorem makeRHS_width (K den len:Word) (scale:ℕ→Word×ℕ) (w:ℕ)
    (h4:4≤w) (hK:K.length≤w) (hD:den.length≤w) (hL:len.length≤w) (S:∀j,(scale j).1.length≤w) (r:RHS) :
    (makeRHS K den len scale r).1.fraction.width≤1+8*w := by
  have P (as:List Word) (n:as.length≤4) (q:∀x∈as,x.length≤w) : (productTape as).1.length≤1+8*w :=
    (productTape_bounds as w q).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right w (by omega)) 1)
  cases r with
  | zero=>change max 0 1≤_;omega
  | one=>change max 1 1≤_;omega
  | two=>change max 2 1≤_;omega
  | inv j=>change max 1 (scale j).1.length≤_;have H:=S j;omega
  | mass j=>
    let l:List Word:=[den,tagTen,K,(scale j).1]
    have V:=P l (by simp [l]) (by intro x hx;simp [l] at hx;rcases hx with rfl|rfl|rfl|rfl;exact hD;exact h4;exact hK;exact S j)
    have D:=difference_limits (productTape l).1 len
    change max (difference (productTape l).1 len).1.word.length 1≤_;omega
  | diam i j=>
    let l:List Word:=[den,tagFour,K,(scale i).1]
    have V:=P l (by simp [l]) (by intro x hx;simp [l] at hx;rcases hx with rfl|rfl|rfl|rfl;exact hD;exact (by change 3≤_;omega);exact hK;exact S i)
    change max (productTape l).1.length (scale j).1.length≤_;have H:=S j;omega
  | swing=>
    let l:List Word:=[den,tagTwo,K]
    have V:=P l (by simp [l]) (by intro x hx;simp [l] at hx;rcases hx with rfl|rfl|rfl;exact hD;exact (by change 2≤_;omega);exact hK)
    change max (productTape l).1.length 1≤_;omega
#print axioms WireQ.fraction_read
#print axioms makeRHS_width
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
