import KiwiLean.R412.UniformCount

/-!
# R412: concatenating finite tapes for an adaptive procedure

The next test can depend on the entire previous transcript. Its
uniform upper bound is only required after a successful prefix.
All statements count exact finite sets of inputs.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.PrivateGrid

variable {α β : Type*} [Fintype α] [Fintype β]

theorem prob_bind [Nonempty α] [Nonempty β] (P : α → Prop) (F : α × β → Prop)
    {p : ℝ} (hp : 0 ≤ p) (h : ∀ a, ¬ P a → prob (fun b => F (a,b)) ≤ p) :
    prob F ≤ prob P + p := by
  let A : ℝ := Fintype.card α
  let B : ℝ := Fintype.card β
  have ha : 0 < A := by unfold A; exact_mod_cast Fintype.card_pos
  have hb : 0 < B := by unfold B; exact_mod_cast Fintype.card_pos
  have hs (a : α) : (∑ b, if F (a,b) then (1:ℝ) else 0) ≤
      ((if P a then 1 else 0) + p) * B := by
    by_cases hw : P a
    · rw [ite_eq_left hw]
      refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) ?_) ?_
      · intro b _
        split <;> norm_num
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact le_mul_of_one_le_left hb.le (le_add_of_nonneg_right hp)
    rw [ite_eq_right hw,zero_add]
    exact (div_le_iff₀ hb).mp ((prob_indicator _).symm.trans_le (h a hw))
  rw [prob_indicator,prob_indicator,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  apply (div_le_iff₀ (mul_pos ha hb)).mpr
  refine (sum_le_sum (fun a _ => hs a)).trans_eq ?_
  rw [← sum_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  change (_ + A*p)*B = (_/A+p)*(A*B)
  field_simp

theorem finite_budget {A : ℕ} (T : ℕ) (ht : 2*A ≤ T) :
    (A:ℝ) * (1/2:ℝ)^T ≤ 1/2 := by
  have hh : 2 * (A:ℝ) ≤ 2^T := by exact_mod_cast ht.trans Nat.lt_two_pow_self.le
  rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

#print axioms prob_bind
end KiwiLean.R412.PrivateGrid
