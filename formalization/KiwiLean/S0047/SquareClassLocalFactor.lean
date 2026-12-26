import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! Local combinatorial coefficient for the source-free square-class
centralizer sum. One j-block contains a original odd-j cycles and b
original 2j cycles (a=0 for even j); squaring gives a+2b j-cycles.
This file checks the integer local coefficient, not yet the global
cycle partition bijection or a particular finite Specht degree. -/
namespace KiwiLean.S0047
open scoped BigOperators
noncomputable section

def pairCount (b : ℕ) : ℕ := ∏ i ∈ Finset.range b, (2*i+1)

theorem factorial_pairCount (b : ℕ) :
    (2*b).factorial = 2^b*b.factorial*pairCount b := by
  induction b with
  | zero => simp [pairCount]
  | succ b ih =>
    rw [show 2*(b+1)=2*b+1+1 by omega, Nat.factorial_succ,Nat.factorial_succ,ih,
      pow_succ,Nat.factorial_succ,show pairCount (b+1)=pairCount b*(2*b+1) by
        simp [pairCount,Finset.prod_range_succ]]
    ring

theorem choose_pairCount (a b : ℕ) :
    (a+2*b).choose (2*b)*pairCount b*a.factorial*(2^b*b.factorial) =
      (a+2*b).factorial := by
  have H := Nat.choose_mul_factorial_mul_factorial (n:=a+2*b) (k:=2*b) (by omega)
  rw [show a+2*b-2*b=a by omega, factorial_pairCount] at H
  calc
    _ = (a+2*b).choose (2*b)*(2^b*b.factorial*pairCount b)*a.factorial := by ring
    _ = _ := H

/-- Ratio of the squared class centralizer's j-local factor to the two
original local factors. The rational ratio is an actual integer. -/
theorem squareClass_local_factor (j a b : ℕ) (hj : 0 < j) :
    ((j:ℚ)^(a+2*b)*((a+2*b).factorial:ℚ)) /
      ((j:ℚ)^a*(a.factorial:ℚ)*(2*(j:ℚ))^b*(b.factorial:ℚ)) =
      ((a+2*b).choose (2*b)*pairCount b*j^b : ℕ) := by
  have hJ : (j:ℚ)≠0 := by exact_mod_cast hj.ne'
  have ha : (a.factorial:ℚ)≠0 := by exact_mod_cast (Nat.factorial_pos a).ne'
  have hb : (b.factorial:ℚ)≠0 := by exact_mod_cast (Nat.factorial_pos b).ne'
  have hF := congrArg (fun n : ℕ => (n:ℚ)) (choose_pairCount a b)
  push_cast at hF ⊢
  rw [← hF,pow_add,pow_mul,mul_pow]
  field_simp [hJ,ha,hb]
  ring

#print axioms factorial_pairCount
#print axioms choose_pairCount
#print axioms squareClass_local_factor
end
end KiwiLean.S0047
