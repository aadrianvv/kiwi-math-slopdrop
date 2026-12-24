import KiwiLean.R412.GammaLoad
import KiwiLean.R412.DirectionalMetric

/-!
# R412: the unnormalized score from one profile net

For all pairs the normalized sum controls the total signed score
difference. When the signs agree, the same unnormalized sum
bounds the maximum of every component, including the sum itself.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Net

variable {X J : Type*} [Fintype J] (Q : Net X J) {x z : X} {r : ℝ}

def total (x : X) := ∑ i, (Q.beta i x - Q.beta i Q.left)

theorem total_eq (x : X) : Q.total x = Q.gamma x * Q.norm := by
  rw [gamma,div_mul_cancel₀ _ Q.norm_pos.ne']
  rfl

theorem total_difference (x z : X) :
    Q.total z - Q.total x = ∑ i, (Q.beta i z - Q.beta i x) := by
  rw [Q.total_eq,Q.total_eq,← sub_mul,Q.gamma_normalize]

theorem total_le (h : Q.direct x z r) : |Q.total x-Q.total z| ≤ r*Q.norm := by
  rw [Q.total_eq,Q.total_eq,← sub_mul,abs_mul,abs_of_pos Q.norm_pos]
  exact mul_le_mul_of_nonneg_right h.1 Q.norm_pos.le

theorem peak_le_total (h : ∀ i, Q.beta i x ≤ Q.beta i z) :
    Q.peak x z ≤ Q.total z-Q.total x := by
  rw [Q.total_difference]
  apply Q.peak_le.mpr
  have hn (i : J) (_ : i ∈ (univ : Finset J)) : 0 ≤ Q.beta i z-Q.beta i x := sub_nonneg.mpr (h i)
  constructor
  · have hh : 0 ≤ Q.gamma z-Q.gamma x := by
      apply nonneg_of_mul_nonneg_left _ Q.norm_pos
      rw [Q.gamma_normalize]
      exact sum_nonneg hn
    rw [abs_sub_comm,abs_of_nonneg hh,← Q.gamma_normalize]
    exact le_mul_of_one_le_right hh Q.norm_ge
  · intro i
    rw [abs_sub_comm,abs_of_nonneg (hn i (mem_univ _))]
    exact single_le_sum hn (mem_univ i)

theorem total_mono (h : ∀ i, Q.beta i x ≤ Q.beta i z) : Q.total x ≤ Q.total z :=
  sub_nonneg.mp (((abs_nonneg _).trans (Q.peak_bound x z none)).trans (Q.peak_le_total h))

end KiwiLean.R412.Net
