import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# R399 §5: fixed parameters

Taking q = 2^(2s), w = 18s reduces the probe inequality to the
constant factor being below 2^(2s). The budget is quadratic in s;
the elementary bound s² ≤ 2^s for s ≥ 4 absorbs it.
-/

set_option autoImplicit false

namespace KiwiLean.R399

private theorem parameter_growth {s : ℕ} (h : 4 ≤ s) : s^2 ≤ 2^s := by
  induction s, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

private theorem parameter_budget (a b s : ℕ) (hs : 4 ≤ s)
    (hc : 8*(2*a*b + 4*(2*a*18+2)*a*b*18) ≤ s) :
    8*(2*a*b + 4*(2*a*(18*s)+2)*a*b*(18*s)) ≤ 2^(2*s) := by
  have hp : 1 ≤ s := by omega
  have he : 2*a*(18*s)+2 ≤ (2*a*18+2)*s := by
    rw [Nat.add_mul, Nat.mul_assoc (2*a)]
    omega
  have hh : 2*a*b ≤ 2*a*b*s^2 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)
  calc
    _ ≤ 8*(2*a*b*s^2 + 4*((2*a*18+2)*s)*a*b*(18*s)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hh (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)))))
    _ = (8*(2*a*b + 4*(2*a*18+2)*a*b*18))*s^2 := by ring
    _ ≤ 2^s * 2^s := Nat.mul_le_mul (hc.trans (Nat.lt_two_pow_self.le)) (parameter_growth hs)
    _ = _ := by rw [two_mul,pow_add]

/-- Simultaneous solution of the probe and total-cost inequalities.
The parameters depend only on a,b, never on a graph or its size. -/
theorem exists_parameters {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ q k w : ℕ, 2 ≤ q ∧ k = 128*(4*a)*a*q^2 ∧ 1 ≤ k ∧
      (a*(8*k^2))^2 < 2^w ∧ 8*(2*a*b + 4*(2*a*w+2)*a*b*w) ≤ q := by
  let c := 128*(4*a)*a
  let A := (a*(8*c^2))^2
  let B := 8*(2*a*b + 4*(2*a*18+2)*a*b*18)
  let s := A + B + b + 4
  have hs : 4 ≤ s := by unfold s; omega
  have he : A < 2^(2*s) := lt_of_le_of_lt (by unfold s; omega) Nat.lt_two_pow_self
  let q := 2^(2*s)
  have hq : 2 ≤ q := by
    have := Nat.lt_two_pow_self (n := 2*s)
    unfold q
    omega
  have hc : 0 < c := Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.mul_pos (by decide) ha)) ha
  have hq' : 0 < q := by omega
  refine ⟨q,c*q^2,18*s,hq,rfl,Nat.mul_pos hc (Nat.pow_pos hq'),?_,
    parameter_budget a b s hs (show B ≤ s by unfold s; omega)⟩
  calc
    (a*(8*(c*q^2)^2))^2 = A * q^8 := by unfold A; ring
    _ < 2^(2*s) * q^8 := Nat.mul_lt_mul_of_pos_right he (Nat.pow_pos hq')
    _ = 2^(18*s) := by unfold q; rw [← pow_mul,← pow_add]; congr 1; omega

end KiwiLean.R399
