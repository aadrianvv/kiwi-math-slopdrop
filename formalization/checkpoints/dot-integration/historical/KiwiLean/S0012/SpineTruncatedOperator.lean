import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A sharper operator estimate: retain the finite cutoff mass in the
centered decomposition. It avoids any separate weak law for the normalized
cutoff function; only contraction and truncated centered decay are used. -/
namespace KiwiLean.S0012
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm inequality underlying the bounded-cutoff rank-one estimate.
For h=1_H/Q(H), |c|≤√Q(D)||f|| and ||h||=1/√Q(H); thus the constant
term is sqrt(Q(D)/Q(H)), strictly below 1 for sufficiently large H. -/
theorem truncated_operator_bound (P : E→L[ℝ] E) (g h : E) (c C H ε F : ℝ)
    (hC : 0≤C) (hH : 0≤H) (hε : 0≤ε) (_hF : 0≤F)
    (hg : ‖g‖≤F) (hh : ‖h‖≤H) (hc : |c|≤C*F)
    (hContraction : ∀ x : E, ‖P x‖≤‖x‖)
    (hCenter : ‖P (g-c•h)‖≤ε*‖g-c•h‖) :
    ‖P g‖≤(C*H+ε*(1+C*H))*F := by
  have hn : ‖g-c•h‖≤(1+C*H)*F := calc
    _ ≤ ‖g‖+‖c•h‖ := norm_sub_le _ _
    _ ≤ F+|c|*H := by rw [norm_smul,Real.norm_eq_abs]; exact add_le_add hg (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
    _ ≤ F+(C*F)*H := add_le_add_left (mul_le_mul_of_nonneg_right hc hH) _
    _ = _ := by ring
  have e : P g=P (g-c•h)+c•P h := by rw [map_sub,map_smul,sub_add_cancel]
  calc
    ‖P g‖ ≤ ‖P (g-c•h)‖+‖c•P h‖ := by rw [e]; exact norm_add_le _ _
    _ ≤ ε*‖g-c•h‖+|c|*H := by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add hCenter (mul_le_mul_of_nonneg_left ((hContraction h).trans hh) (abs_nonneg _))
    _ ≤ ε*((1+C*H)*F)+(C*F)*H := add_le_add (mul_le_mul_of_nonneg_left hn hε) (mul_le_mul_of_nonneg_right hc hH)
    _ = _ := by ring

/-- Small outside-indicator weight turns the strict cutoff contraction into
a global tilted-operator contraction. This is the operator part of the
Chernoff avoidance proof. -/
theorem tilted_operator_norm (A B : E→L[ℝ] E) (ρ t : ℝ) (hρ : ‖A‖≤ρ) (hB : ‖B‖≤1) (ht : 0≤t) :
    ‖A+t•B‖≤ρ+t := calc
  _ ≤ ‖A‖+‖t•B‖ := norm_add_le _ _
  _ = ‖A‖+t*‖B‖ := by rw [norm_smul,Real.norm_of_nonneg ht]
  _ ≤ ρ+t*1 := add_le_add hρ (mul_le_mul_of_nonneg_left hB ht)
  _ = _ := by ring

#print axioms truncated_operator_bound
#print axioms tilted_operator_norm
end
end KiwiLean.S0012
