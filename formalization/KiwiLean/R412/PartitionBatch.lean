import KiwiLean.R412.TrialProbability

/-!
# R412: the success probability of one batch of partition trials
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412

namespace PrivateGrid

theorem union_estimate {Ω ι : Type*} [Fintype Ω] [Fintype ι] (F : ι → Ω → Prop) {B : ℝ}
    (h : ∀ i, prob (F i) ≤ B) :
    prob (fun w => ∃ i, F i w) ≤ Fintype.card ι * B := by
  refine (prob_exists F).trans ?_
  exact (sum_le_sum (fun i _ => h i)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

end PrivateGrid

namespace Shifts
open PrivateGrid

variable {X : Type*} [Fintype X] {M r : ℕ} (D : PseudoMetricSpace X) {p : ℝ}

abbrev Batch (X : Type*) (M : ℕ) := Fin M → Trial X M

def fails (D : PseudoMetricSpace X) (p : ℝ) (u : Batch X M) : Prop :=
  (∃ i, ¬ valid (u i)) ∨
    (∃ i, ∃ x, u i ∈ crowd D p x M) ∨ ∃ x, ∀ i, ¬padded D p (u i) x

theorem prob_invalid_batch (hr : 64*r ≤ M) :
    prob (fun u : Batch X M => ∃ i, ¬valid (u i)) ≤
      M * (Fintype.card X / (2:ℝ)^r) := by
  conv_rhs => rw [← Fintype.card_fin M]
  refine union_estimate (fun i (u : Batch X M) => ¬valid (u i)) ?_
  intro i
  rw [prob_at (fun v : Trial X M => ¬valid v) i]
  exact (prob_invalid M).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem prob_crowded_batch (hp : 0 < p) (hr : 64*r ≤ M) :
    prob (fun u : Batch X M => ∃ i, ∃ x, u i ∈ crowd D p x M) ≤
      M * (Fintype.card X / (2:ℝ)^r) := by
  refine le_trans (union_estimate (fun i (u : Batch X M) => ∃ x, u i ∈ crowd D p x M)
    (B := Fintype.card X * (1/(2:ℝ)^r)) ?_) ?_
  · intro i
    refine union_estimate (fun x (u : Batch X M) => u i ∈ crowd D p x M) ?_
    intro x
    rw [prob_at (fun v : Trial X M => v ∈ crowd D p x M) i]
    exact prob_crowd D hp x hr
  · rw [Fintype.card_fin]
    exact le_of_eq (by ring)

theorem prob_unpadded_batch (hp : 0 < p) (hr : 64*r ≤ M)
    (hn : 2*Fintype.card X ≤ 2^M) :
    prob (fun u : Batch X M => ∃ x, ∀ i, ¬padded D p (u i) x) ≤
      Fintype.card X / (2:ℝ)^r := by
  rw [div_eq_mul_one_div]
  refine union_estimate (fun x (u : Batch X M) => ∀ i, ¬padded D p (u i) x) ?_
  intro x
  rw [prob_all (fun v : Trial X M => ¬padded D p v x),Fintype.card_fin]
  calc
    _ ≤ ((31:ℝ)/32)^M := pow_le_pow_left₀ (prob_nonneg _) (prob_missed D hp x hn) _
    _ ≤ ((31:ℝ)/32)^(64*r) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    _ ≤ _ := by
      rw [pow_mul,← one_pow (M := ℝ) r,← div_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem prob_fails (hp : 0 < p) (hr : 64*r ≤ M)
    (hn : 2*Fintype.card X ≤ 2^M) (hsize : 2*Fintype.card X*(2*M+1) ≤ 2^r) :
    prob (fails (M := M) D p) ≤ 1/2 := by
  unfold fails
  refine (prob_or _ _).trans ?_
  have h₀ := prob_invalid_batch (X := X) hr
  have h₁ := prob_crowded_batch D hp hr
  have h₂ := prob_unpadded_batch D hp hr hn
  have h₃ := (prob_or _ _).trans (add_le_add h₁ h₂)
  apply (add_le_add h₀ h₃).trans
  have hh : 2*(Fintype.card X:ℝ)*(2*M+1) ≤ 2^r := by exact_mod_cast hsize
  field_simp
  linarith

end Shifts
end KiwiLean.R412
