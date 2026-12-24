import KiwiLean.R552.CutTotals
import KiwiLean.R552.ClassTally

/-!
# Exact integrality of the number of majority classes

At most 4004 W d units of size adjustment are necessary in all
classes together. Since there are 2qd vertices, the nearest-multiple
argument gives exactly 2q classes for W < 1 / 100000.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Rounding
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ}

def imbalance (d : ℕ) := ∑ C ∈ classes G d, |(C.card:ℝ) - d|

variable {G}
namespace Small
variable (h : Small G d)
include h

theorem imbalance_bound : imbalance G d ≤ 4004 * errorRatio G d * d := by
  have he := h.group_total_cost
  rw [h.all_classes (fun C => |(C.card:ℝ) - d|)] at he
  have hu : d * imbalance G d ≤
      2 * ∑ C ∈ classes G d, (C.card:ℝ) * |(C.card:ℝ) - d| := by
    rw [imbalance,mul_sum,mul_sum]
    refine sum_le_sum fun C hc => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.class_large hc) (abs_nonneg _)
  apply le_of_mul_le_mul_left _ h.pos
  linarith

theorem count_close :
    |(Fintype.card V:ℝ) - (classes G d).card * (d:ℝ)| < d := by
  have he : |(∑ C ∈ classes G d, (C.card:ℝ)) - (classes G d).card * (d:ℝ)| ≤ imbalance G d := by
    unfold imbalance
    rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hn : (Fintype.card V:ℝ) = (∑ C ∈ classes G d, (C.card:ℝ)) + (exceptions G d).card := by
    exact_mod_cast h.total_vertices.symm
  rw [hn,add_sub_right_comm]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (exceptions G d).card)]
  linarith [h.imbalance_bound,h.exceptions_le,mul_lt_mul_of_pos_right h.tiny h.pos,h.pos]

theorem class_count {q : ℕ} (hn : Fintype.card V = 2*q*d) : (classes G d).card = 2*q := by
  have he := h.count_close
  rw [hn,Nat.cast_mul] at he
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  rcases lt_trichotomy (classes G d).card (2*q) with hlt | heq | hgt
  · have hs : ((classes G d).card:ℝ) + 1 ≤ ((2*q : ℕ):ℝ) := by exact_mod_cast hlt
    linarith [mul_le_mul_of_nonneg_right hs h.pos.le]
  · exact heq
  · have hs : ((2*q : ℕ):ℝ) + 1 ≤ ((classes G d).card:ℝ) := by exact_mod_cast hgt
    linarith [mul_le_mul_of_nonneg_right hs h.pos.le]

#print axioms imbalance_bound
#print axioms class_count
end Small
end KiwiLean.R552.Rounding
