import KiwiLean.R412.AdaptiveTape

/-!
# R412: the success bound for a single tape across three draws

A passing LP run determines a fresh partition problem. Its partitions
determine a fresh grid problem. Bounds are only required on the actual
successful prefixes. No unconditional independence of the *events* is
assumed.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.PrivateGrid

variable {α β γ A B C : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty α] [Nonempty β] [Nonempty γ]

theorem success_product (P : α → Prop) (F : α × β → Prop) {p q : ℝ}
    (hp : p ≤ prob P) (hq : 0 ≤ q) (h : ∀ a, P a → q ≤ prob (fun b => F (a,b))) :
    p*q ≤ prob F := by
  let u : ℝ := Fintype.card α
  let v : ℝ := Fintype.card β
  have hu : 0 < u := by unfold u; exact_mod_cast Fintype.card_pos
  have hv : 0 < v := by unfold v; exact_mod_cast Fintype.card_pos
  have hs (a : α) : (if P a then (1:ℝ) else 0)*q*v ≤
      ∑ b, if F (a,b) then (1:ℝ) else 0 := by
    split
    · next ha =>
      rw [one_mul]
      exact (le_div_iff₀ hv).mp ((h a ha).trans_eq (prob_indicator _))
    rw [zero_mul,zero_mul]
    exact sum_nonneg fun _ _ => by split <;> norm_num
  apply (mul_le_mul_of_nonneg_right hp hq).trans
  rw [prob_indicator,prob_indicator,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  apply (le_div_iff₀ (mul_pos hu hv)).mpr
  refine le_trans ?_ (sum_le_sum (fun a _ => hs a))
  rw [← sum_mul,← sum_mul]
  change (_/u*q)*(u*v) ≤ _
  exact le_of_eq (by field_simp)

theorem half_not_none (f : α → Option A) (hf : prob (fun a => f a = none) ≤ 1/2) :
    (1:ℝ)/2 ≤ prob (fun a => f a ≠ none) := by
  rw [prob_not (fun a => f a = none)]
  linarith

theorem three_tapes (f : α → Option A) (g : A → β → Option B) (h : A → B → γ → Option C)
    (hf : prob (fun a => f a = none) ≤ 1/2)
    (hg : ∀ a x, f a = some x → prob (fun b => g x b = none) ≤ 1/2)
    (hh : ∀ a x, f a = some x → ∀ b y, g x b = some y → prob (fun c => h x y c = none) ≤ 1/2)
    (F : α × β × γ → Option C)
    (he : ∀ a b c, F (a,b,c) = (f a).bind (fun x => (g x b).bind fun y => h x y c)) :
    prob (fun w => F w = none) ≤ 7/8 := by
  have hc : (1:ℝ)/2*(1/2*(1/2)) ≤ prob (fun w => F w ≠ none) := by
    refine success_product _ _ (half_not_none f hf) (by norm_num) ?_
    intro a ha
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp ha
    refine success_product _ _ (half_not_none _ (hg a x hx)) (by norm_num) ?_
    intro b hb
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hb
    simp only [he,hx,hy,Option.bind]
    exact half_not_none _ (hh a x hx b y hy)
  rw [prob_not (fun w => F w = none)] at hc
  linarith

omit [Nonempty α] in
theorem expected_eight (bad : α → Prop) (h : prob bad ≤ 7/8) :
    ∃ T : ℝ, HasSum (rejectPrefix bad) T ∧ T ≤ 8 := by
  have hu := prob_nonneg bad
  refine ⟨(1-prob bad)⁻¹,?_,?_⟩
  · rw [show rejectPrefix bad = fun n => (prob bad)^n from funext (reject_eq bad)]
    exact hasSum_geometric_of_lt_one hu (by linarith)
  exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)

#print axioms three_tapes
#print axioms expected_eight
end KiwiLean.R412.PrivateGrid
