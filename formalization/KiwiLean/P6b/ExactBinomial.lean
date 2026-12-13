import Mathlib

/-! A uniform finite version of the negligible rectangle estimate.
Vandermonde avoids dividing by factorials; the gain from each spare
binomial index is at least 16 once S ≥ 16d. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

variable {S n i j r d m : ℕ}

theorem shorter_rows (S m : ℕ) :
    S * (∑ r ∈ range m, (S+r).choose r) ≤ m * (S+m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add]
    calc
      _ ≤ m * (S+m).choose m + S * (S+m).choose m := Nat.add_le_add_right ih _
      _ ≤ (S+m+1) * (S+m).choose m := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      _ = _ := by
        rw [Nat.add_one_mul_choose_eq,← Nat.add_assoc S m 1,mul_comm]

private theorem product_choose (hn : n ≤ 2*S) (a b : ℕ) :
    n.choose a * n.choose b ≤ 4^(a+b) * (S+(a+b)).choose (a+b) := by
  have hh : n.choose a * n.choose b ≤ (n+n).choose (a+b) := by
    rw [Nat.add_choose_eq]
    exact single_le_sum (f := fun ij : ℕ × ℕ ↦ n.choose ij.1 * n.choose ij.2)
      (fun _ _ ↦ Nat.zero_le _) (show (a,b) ∈ antidiagonal (a+b) by simp)
  refine hh.trans ((Nat.choose_le_choose (a+b) (show n+n ≤ 4*S by omega)).trans ?_)
  generalize a+b = r
  apply le_of_mul_le_mul_left _ (Nat.factorial_pos r)
  rw [← Nat.descFactorial_eq_factorial_mul_choose,mul_left_comm,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  refine ((4*S).descFactorial_le_pow r).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : S ≤ S+r+1-r) r).trans
    ((S+r).pow_sub_le_descFactorial r))

private theorem grow_step (h : 16*(r+1) ≤ S) :
    16 * (S+r).choose r ≤ (S+(r+1)).choose (r+1) := by
  apply le_of_mul_le_mul_right _ (Nat.succ_pos r)
  rw [← Nat.add_assoc S r 1,← Nat.add_one_mul_choose_eq]
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem grow_rows (hr : r ≤ m) (hm : 16*m ≤ S) :
    16^(m-r) * (S+r).choose r ≤ (S+m).choose m := by
  induction m,hr using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    rw [show (m+1)-r = (m-r)+1 by omega,pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left 16 (ih (by omega))).trans (grow_step hm)

private theorem square_le (hd : 4 ≤ d) : d^2 ≤ 2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d h ih =>
    rw [pow_succ (2:ℕ) d]
    nlinarith

private theorem powers (hd : 4 ≤ d) (hr : 2*r ≤ d) :
    d^2 * 4^r ≤ 256 * 16^(d-2-r) := by
  refine (Nat.mul_le_mul_right (4^r) (square_le hd)).trans ?_
  rw [show 4 = (2:ℕ)^2 by decide,show 256 = (2:ℕ)^8 by decide,
    show 16 = (2:ℕ)^4 by decide,← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rectangle_binomial (hn : n ≤ 2*S) (hS : 16*d ≤ S)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hij : i*j ≤ d) :
    d^2 * (n.choose (i-1) * n.choose (j-1)) ≤ 256 * (S+(d-2)).choose (d-2) := by
  have hd : 4 ≤ d := (Nat.mul_le_mul hi hj).trans hij
  let r := i-1+(j-1)
  have hr : 2*r ≤ d := by
    have hh : 2*i+2*j ≤ i*j+4 := by nlinarith only [hi,hj]
    unfold r
    omega
  calc
    _ ≤ d^2 * (4^r * (S+r).choose r) := Nat.mul_le_mul_left _ (product_choose hn _ _)
    _ = d^2 * 4^r * (S+r).choose r := (mul_assoc _ _ _).symm
    _ ≤ 256 * 16^(d-2-r) * (S+r).choose r := Nat.mul_le_mul_right _ (powers hd hr)
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (grow_rows (by omega) (by omega))

#print axioms shorter_rows
#print axioms rectangle_binomial
end
end KiwiLean.P6b.Exact
