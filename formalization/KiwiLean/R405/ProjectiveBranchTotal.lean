import KiwiLean.R405.ReciprocalWronskian
import KiwiLean.R405.ProjectiveRootTotal

namespace KiwiLean.R405
open Polynomial
open scoped Polynomial
noncomputable section
variable {F : Type*} [Field F]

theorem root_order_neg (P : F[X]) (z : F) :
    (-P).rootMultiplicity z = P.rootMultiplicity z := by
  by_cases hn : P = 0
  · simp [hn]
  · have Hneg : -P = C (-1:F)*P := by simp
    rw [Hneg,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr (by simp)) hn),rootMultiplicity_C,zero_add]

/-- Exact ordinary sphere branch count in the two homogeneous charts, stated
as the original Wronskian's finite root multiplicities plus the actual
reciprocal Wronskian's root order at infinity. -/
theorem projective_branch_total [DecidableEq F] (n : ℕ) (hn : 1≤n) (P Q : F[X])
    (hP : P.natDegree≤n) (hQ : Q.natDegree≤n)
    (hW : P.derivative*Q-P*Q.derivative ≠ 0)
    (hSplit : (P.derivative*Q-P*Q.derivative).Splits) :
    (∑ z ∈ (P.derivative*Q-P*Q.derivative).roots.toFinset,
      (P.derivative*Q-P*Q.derivative).rootMultiplicity z) +
      ((reflect n P).derivative*reflect n Q-reflect n P*(reflect n Q).derivative).rootMultiplicity 0 =
      2*n-2 := by
  rw [reciprocal_wronskian n hn P Q hP hQ,root_order_neg]
  exact projective_root_total _ _ hW (wronskian_degree_bound n hn P Q hP hQ) hSplit

#print axioms projective_branch_total
end
end KiwiLean.R405
