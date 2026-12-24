import KiwiLean.R412.GuessState

/-!
# R412: the expected number of rounds for heterogeneous guesses

Each guess uses its own finite tape type. For every fixed guess
the probability of still waiting after n rounds is exactly the
nth power of its one-tape retry probability. The union bound does
not require independence of completion times across guesses.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.PrivateGrid.Arena

private theorem left_prob {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (P : α → Prop) :
    prob (fun w : α × β => P w.1) = prob P := by
  have hb : (Fintype.card β:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [prob_indicator,prob_indicator,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  change (∑ x, ∑ _ : β, if P x then (1:ℝ) else 0) /
    ((Fintype.card α:ℝ)*Fintype.card β) = _
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [mul_comm (Fintype.card β:ℝ),mul_div_mul_right _ _ hb]

variable {I A : Type*} [Fintype I] [DecidableEq I] {B : I → Type*}
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    (f : ∀ i, B i → Guarded (Offer A)) (l : List I)

theorem one_column (i : I) (P : B i → Prop) :
    prob (fun w : ∀ j, B j => P (w i)) = prob P := by
  let e := Equiv.piSplitAt i B
  exact (prob_equiv e (fun x => P x.1)).trans (left_prob _)

theorem waiting (i : I) (n : ℕ) :
    prob (fun w => round f n w i = none) = (prob fun u => f i u = none)^n := by
  simp only [round,first_none]
  rw [prob_all (fun u : ∀ j, B j => f i (u i) = none),Fintype.card_fin,
    one_column i (fun u => f i u = none)]

def unfinished (n : ℕ) := prob (fun w => read f l n w = none)

variable (h : ∀ i, prob (fun u => f i u = none) ≤ 7/8)
include h

theorem deadline (n : ℕ) :
    unfinished f l n ≤ Fintype.card I * (7/8:ℝ)^n := by
  let P (i : I) (w : Fin n → ∀ i, B i) := round f n w i = none
  have hh (i : I) : prob (P i) ≤ (7/8:ℝ)^n := by
    rw [show prob (P i) = _ from waiting f i n]
    exact pow_le_pow_left₀ (prob_nonneg _) (h i) _
  refine (prob_mono ?_).trans ((prob_exists P).trans
    ((sum_le_sum (fun i _ => hh i)).trans_eq (by simp)))
  intro w hw
  rw [read_eq,pending] at hw
  exact ⟨hw.choose,hw.choose_spec.2⟩

theorem expected_rounds :
    ∃ t : ℝ, HasSum (unfinished f l) t ∧ t ≤ 8*Fintype.card I := by
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 7/8)
    (by norm_num : (7:ℝ)/8 < 1)).mul_left (Fintype.card I:ℝ)
  have hs : Summable (unfinished f l) := Summable.of_nonneg_of_le
    (fun _ => prob_nonneg _) (deadline f l h) hh.summable
  exact ⟨_,hs.hasSum,(hasSum_le (deadline f l h) hs.hasSum hh).trans_eq (by ring)⟩

#print axioms waiting
#print axioms expected_rounds
end KiwiLean.R412.PrivateGrid.Arena
