import KiwiLean.AuditC3Packing

namespace KiwiLean.AuditC3
open Finset

def packedBase : ℕ := 2^640
def packedScale : ℕ := 2^384

theorem betaDenominator_inc (d n : ℕ) :
    betaDenominator d (n+1) = betaDenominator d n*(n+d+2)/(n+1) := by
  apply Nat.eq_div_of_mul_eq_right (by omega)
  rw [Nat.mul_comm (n+1)]
  unfold betaDenominator
  have hh := Nat.choose_mul_succ_eq (n+d) d
  rw [show n+d+1-d=n+1 by omega] at hh
  calc
    (n + 1 + d + 1) * (n + 1 + d).choose d * (n+1) =
       (n+d+2)*((n+d+1).choose d*(n+1)) := by
      rw [show n+1+d+1=n+d+2 by omega, show n+1+d=n+d+1 by omega, Nat.mul_assoc]
    _ = _ := by rw [← hh]; ac_rfl

def betaStep (d : ℕ) (acc : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  (acc.1 + ((packedScale/acc.2) <<< (640*i)), acc.2*(i+d+2)/(i+1))

def foldedBeta (d len : ℕ) : ℕ × ℕ :=
  (List.range len).foldl (betaStep d) (0,d+1)

theorem packCoeffs_succ_right (B n : ℕ) (f : ℕ → ℕ) :
    packCoeffs B (n+1) f = packCoeffs B n f + f n * B^n := by
  simp only [packCoeffs, sum_range_succ]

theorem foldedBeta_spec (d len : ℕ) :
    foldedBeta d len =
      (packCoeffs packedBase len (fun i => packedScale/betaDenominator d i), betaDenominator d len) := by
  induction len with
  | zero => simp [foldedBeta, packCoeffs, betaDenominator]
  | succ n ih =>
    rw [show foldedBeta d (n+1) = betaStep d (foldedBeta d n) n by
      simp [foldedBeta, List.range_succ, List.foldl_append]]
    rw [ih]
    have hp : 2^(640*n) = packedBase^n := by rw [packedBase, pow_mul]
    simp only [betaStep, Nat.shiftLeft_eq, hp, ← betaDenominator_inc]
    rw [packCoeffs_succ_right]

#print axioms foldedBeta_spec
end KiwiLean.AuditC3
