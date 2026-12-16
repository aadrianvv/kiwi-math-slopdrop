import KiwiLean.R552.Opposite

/-!
# Summing errors without a factor for the number of blocks

Each bad vertex occurs in fewer than 2d majority cuts; each local
rounding loss is summed once. The resulting bounds are uniform in q.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Rounding
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ}

namespace Small

variable (h : Small G d)
include h

lemma cut_size (a : V) : ((cut G d a).card : ℝ) ≤ 2*d := by
  have he : (∑ _b ∈ cut G d a, (d:ℝ)) ≤ ∑ b ∈ cut G d a, 2 * common G a b :=
    sum_le_sum fun _ hb => ((mem_cut G).mp hb).le
  rw [sum_const,nsmul_eq_mul,← mul_sum] at he
  have hu : (∑ b ∈ cut G d a, common G a b) ≤ (d:ℝ)^2 := by
    rw [← common_row G h.regular a]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => common_nonneg G a b
  apply le_of_mul_le_mul_right _ h.pos
  linarith

lemma total_cut_exceptions :
    (∑ a, (↑(cut G d a \ group G d a).card : ℝ)) ≤
      ((exceptions G d).card:ℝ) * (2*d) := by
  have hh (a : V) : (↑(cut G d a \ group G d a).card : ℝ) =
      ∑ b ∈ exceptions G d, if a ∈ cut G d b then 1 else 0 := by
    rw [sum_boole]
    congr 2
    ext b
    rw [mem_sdiff,mem_group,mem_filter,mem_exceptions,cut_comm G (a := b) (b := a)]
    tauto
  simp_rw [hh]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => 2 * (d:ℝ)) ?_) (by simp)
  intro b _
  have hu : univ.filter (· ∈ cut G d b) = cut G d b := by ext; simp
  rw [sum_boole,hu]
  exact h.cut_size b

lemma global_deficit : deficit G d ≤ errorRatio G d * (d:ℝ)^4 := by
  have hp := h.pos
  rw [errorRatio]
  field_simp
  nlinarith [mul_nonneg hp.le (triangles_nonneg G)]

lemma global_loss : (∑ a, rowLoss G d a) ≤ 2 * errorRatio G d * (d:ℝ)^3 := by
  have he := sum_le_sum (s := univ) (fun a _ => rowLoss_bound G h.regular a)
  rw [← mul_sum,← mul_sum,← deficit] at he
  apply le_of_mul_le_mul_left _ h.pos
  linarith [h.global_deficit]

lemma global_fails : (∑ a, ((fails G d a).card:ℝ)) ≤ 20 * errorRatio G d * (d:ℝ)^2 := by
  have he := sum_le_sum (s := univ) (fun a _ => fails_budget G h.regular a)
  rw [← sum_mul,← mul_sum] at he
  apply le_of_mul_le_mul_right _ h.pos
  linarith [h.global_loss]

lemma group_local_cost (a : V) :
    |((group G d a).card:ℝ) - d| * d ≤
      rowLoss G d a + ((cut G d a \ group G d a).card:ℝ) * d := by
  have he : ((group G d a).card:ℝ) - d = ((cut G d a).card:ℝ) - d -
      ((cut G d a \ group G d a).card:ℝ) := by
    have hu : ((cut G d a \ group G d a).card:ℝ) + ((group G d a).card:ℝ) =
        ((cut G d a).card:ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card (group_subset G a)
    linarith
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sub _ _) h.pos.le) ?_
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (cut G d a \ group G d a).card),add_mul]
  exact add_le_add (cut_error G h.regular a) le_rfl

lemma group_total_cost :
    (∑ a ∈ regularSet G d, |((group G d a).card:ℝ) - d|) ≤ 2002 * errorRatio G d * (d:ℝ)^2 := by
  have he := sum_le_sum (s := univ) (fun a _ => h.group_local_cost a)
  rw [← sum_mul,sum_add_distrib,← sum_mul] at he
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _) ?_
  apply le_of_mul_le_mul_right _ h.pos
  have hx := h.exceptions_le
  linarith [h.global_loss,mul_le_mul_of_nonneg_right h.total_cut_exceptions h.pos.le,
    mul_le_mul_of_nonneg_right hx (sq_nonneg (d:ℝ))]

#print axioms group_total_cost
#print axioms global_fails
end Small
end KiwiLean.R552.Rounding
