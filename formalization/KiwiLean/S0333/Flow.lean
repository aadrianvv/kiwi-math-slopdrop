import KiwiLean.S0333.Chain
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace KiwiLean.S0333

open scoped BigOperators Classical

noncomputable section

variable {α : Type*} [Fintype α]

def outwardWeight (w : α → α → ℝ) (A : Finset α) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ Aᶜ, w i j

def inwardWeight (w : α → α → ℝ) (A : Finset α) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ Aᶜ, w j i

def internalWeight (w : α → α → ℝ) (A : Finset α) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A, w i j

lemma sum_eq_internal_add_outward (w : α → α → ℝ) (A : Finset α) (i : α) :
    (∑ j, w i j) = (∑ j ∈ A, w i j) + ∑ j ∈ Aᶜ, w i j :=
  (A.sum_add_sum_compl (fun j => w i j)).symm

lemma sum_eq_internal_add_inward (w : α → α → ℝ) (A : Finset α) (i : α) :
    (∑ j, w j i) = (∑ j ∈ A, w j i) + ∑ j ∈ Aᶜ, w j i :=
  (A.sum_add_sum_compl (fun j => w j i)).symm

omit [Fintype α] in
lemma internalWeight_swap (w : α → α → ℝ) (A : Finset α) :
    internalWeight w A = ∑ i ∈ A, ∑ j ∈ A, w j i := by
  simpa only [internalWeight] using
    (Finset.sum_comm (s := A) (t := A) (f := w))

lemma net_eq_outward_sub_inward (w : α → α → ℝ) (A : Finset α) :
    (∑ i ∈ A, ((∑ j, w i j) - ∑ j, w j i)) =
      outwardWeight w A - inwardWeight w A := by
  simp only [Finset.sum_sub_distrib]
  simp_rw [sum_eq_internal_add_outward w A, sum_eq_internal_add_inward w A]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hin : (∑ i ∈ A, ∑ j ∈ A, w j i) = internalWeight w A :=
    (internalWeight_swap w A).symm
  rw [hin]
  simp only [outwardWeight, inwardWeight, internalWeight]
  ring

lemma card_eq_net_of_unitSupply (f : α → α → ℝ) (A : Finset α)
    (h : ∀ i ∈ A, (∑ j, f i j) - (∑ j, f j i) = 1) :
    (A.card : ℝ) = outwardWeight f A - inwardWeight f A := by
  rw [← net_eq_outward_sub_inward]
  calc
    (A.card : ℝ) = ∑ _i ∈ A, (1 : ℝ) := by simp
    _ = ∑ i ∈ A, ((∑ j, f i j) - ∑ j, f j i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (h i hi).symm

lemma inwardWeight_nonneg (f : α → α → ℝ) (A : Finset α)
    (hf : ∀ i j, 0 ≤ f i j) : 0 ≤ inwardWeight f A := by
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact hf j i

lemma outwardWeight_le_of_capacity (f p : α → α → ℝ) (c : ℝ) (A : Finset α)
    (h : ∀ i ∈ A, ∀ j ∈ Aᶜ, f i j ≤ c * p i j) :
    outwardWeight f A ≤ c * outwardWeight p A := by
  simp only [outwardWeight, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  exact h i hi j hj

lemma card_le_mul_rawOutwardWeight (f p : α → α → ℝ) (c : ℝ) (A : Finset α)
    (hf : ∀ i j, 0 ≤ f i j)
    (hsupply : ∀ i ∈ A, (∑ j, f i j) - (∑ j, f j i) = 1)
    (hcap : ∀ i ∈ A, ∀ j ∈ Aᶜ, f i j ≤ c * p i j) :
    (A.card : ℝ) ≤ c * outwardWeight p A := by
  calc
    (A.card : ℝ) = outwardWeight f A - inwardWeight f A :=
      card_eq_net_of_unitSupply f A hsupply
    _ ≤ outwardWeight f A := sub_le_self _ (inwardWeight_nonneg f A hf)
    _ ≤ c * outwardWeight p A := outwardWeight_le_of_capacity f p c A hcap

lemma div_card_le_rawOutwardWeight (f p : α → α → ℝ) {c : ℝ} (hc : 0 < c)
    (A : Finset α) (hf : ∀ i j, 0 ≤ f i j)
    (hsupply : ∀ i ∈ A, (∑ j, f i j) - (∑ j, f j i) = 1)
    (hcap : ∀ i ∈ A, ∀ j ∈ Aᶜ, f i j ≤ c * p i j) :
    (A.card : ℝ) / c ≤ outwardWeight p A := by
  apply (div_le_iff₀ hc).mpr
  simpa only [mul_comm] using card_le_mul_rawOutwardWeight f p c A hf hsupply hcap

end

end KiwiLean.S0333
