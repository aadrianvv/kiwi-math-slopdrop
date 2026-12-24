import KiwiLean.R412.Resampling

/-!
# R412: elementary laws for exact finite uniform sampling

Product sampling, single marginals and union bounds by sums of finite
indicators. The normalization is the same grid count used in §7.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.PrivateGrid

variable {Ω ι : Type*} [Fintype Ω] {P Q : Ω → Prop}

def prob (P : Ω → Prop) : ℝ := mass P / Fintype.card Ω

theorem prob_nonneg (P : Ω → Prop) : 0 ≤ prob P := by unfold prob mass; positivity

theorem prob_mono (h : ∀ x, P x → Q x) : prob P ≤ prob Q :=
  div_le_div_of_nonneg_right (mass_mono h) (Nat.cast_nonneg _)

theorem prob_indicator (P : Ω → Prop) :
    prob P = (∑ x, if P x then (1:ℝ) else 0) / Fintype.card Ω := by
  rw [sum_boole]
  rfl

theorem prob_or (P Q : Ω → Prop) : prob (fun w => P w ∨ Q w) ≤ prob P + prob Q := by
  rw [prob_indicator,prob_indicator,prob_indicator,← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum ?_
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq]

theorem prob_not [Nonempty Ω] (P : Ω → Prop) : prob (fun w => ¬P w) = 1 - prob P := by
  have hp : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [prob_indicator,prob_indicator,eq_sub_iff_add_eq,← add_div,← sum_add_distrib,
    div_eq_iff hp,one_mul]
  calc
    _ = ∑ _x : Ω, (1:ℝ) := sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]
    _ = _ := by simp

variable [Fintype ι]

theorem prob_exists (F : ι → Ω → Prop) :
    prob (fun w => ∃ i, F i w) ≤ ∑ i, prob (F i) := by
  simp_rw [prob_indicator]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm (s := (univ : Finset ι))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine sum_le_sum ?_
  intro w _
  let f (i : ι) := if F i w then (1:ℝ) else 0
  have hn (i : ι) : 0 ≤ f i := by unfold f; split <;> simp
  split
  · next h =>
    obtain ⟨i,hi⟩ := h
    exact (show 1 ≤ f i by simp [f,hi]).trans (single_le_sum (fun j _ => hn j) (mem_univ i))
  · exact sum_nonneg fun i _ => hn i

variable [DecidableEq ι]

theorem prob_independent (F : ι → Ω → Prop) :
    prob (fun w : ι → Ω => ∀ i, F i (w i)) = ∏ i, prob (F i) := by
  simp_rw [prob_indicator]
  rw [prod_div_distrib,Fintype.prod_sum (κ := fun _ => Ω),prod_const,card_univ,
    Fintype.card_fun,Nat.cast_pow]
  congr 1
  refine sum_congr rfl ?_
  intro w _
  rw [Fintype.prod_ite_zero]
  split <;> simp_all only [prod_const_one]

theorem prob_all (P : Ω → Prop) :
    prob (fun w : ι → Ω => ∀ i, P (w i)) = (prob P)^(Fintype.card ι) := by
  simpa only [prod_const,card_univ] using prob_independent (fun _ : ι => P)

theorem prob_at [Nonempty Ω] (P : Ω → Prop) (i : ι) :
    prob (fun w : ι → Ω => P (w i)) = prob P := by
  let F (j : ι) (x : Ω) := j = i → P x
  have hh : (fun w : ι → Ω => P (w i)) = fun w => ∀ j, F j (w j) := by
    funext w
    simp [F]
  rw [hh,prob_independent,prod_eq_single i]
  · simp [F]
  · intro j _ hj
    have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    simp [F,hj,prob,mass,hc]
  · simp

end KiwiLean.R412.PrivateGrid
