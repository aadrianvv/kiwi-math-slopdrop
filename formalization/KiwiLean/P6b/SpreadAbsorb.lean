import Mathlib

/-! Absorb all exceptional vertex multipliers at once. An exceptional
vertex has s=c, or else c=a and s≥a. A zero total cost forces all the
assigned, available and actual masses to agree. -/
namespace KiwiLean.P6b.Spread
open Finset
noncomputable section

variable {U : Type} [Fintype U] {a : ℝ} {s z c : U → ℝ}

theorem absorb_mass (ha : 0 < a) (hc : ∀ i, 0 < c i)
    (hs : ∀ i, c i ≤ s i) (hz : ∀ i, s i ≤ z i)
    (ht : ∀ i, s i = c i ∨ c i = a) :
    0 ≤ ∑ i, (z i-c i) ∧
    (∏ i, s i/c i) ≤ Real.exp ((∑ i, (z i-c i))/a) ∧
    ((∑ i, (z i-c i)) = 0 → ∀ i, z i = c i ∧ s i = c i) := by
  have hn (i : U) : 0 ≤ z i-c i := sub_nonneg.mpr ((hs i).trans (hz i))
  refine ⟨sum_nonneg (fun i _ ↦ hn i),?_,?_⟩
  · rw [sum_div,Real.exp_sum]
    refine prod_le_prod₀ (fun i _ ↦ div_nonneg ((hc i).le.trans (hs i)) (hc i).le)
      (fun i _ ↦ ?_)
    rcases ht i with h|h
    · rw [h,div_self (hc i).ne']
      exact Real.one_le_exp_iff.mpr (div_nonneg (hn i) ha.le)
    · refine le_trans ?_ (Real.add_one_le_exp _)
      rw [h,sub_div,div_self ha.ne',sub_add_cancel]
      exact div_le_div_of_nonneg_right (hz i) ha.le
  · intro h i
    have hh := single_le_sum (f := fun k ↦ z k-c k) (fun k _ ↦ hn k) (mem_univ i)
    rw [h] at hh
    constructor <;> linarith only [hh,hs i,hz i]

theorem absorb_product {R γ d : ℝ} (ha : 0 < a) (hc : ∀ i, 0 < c i)
    (hs : ∀ i, c i ≤ s i) (hz : ∀ i, s i ≤ z i)
    (ht : ∀ i, s i = c i ∨ c i = a)
    (hR : R ≤ Real.exp (-γ*d-(∑ i, (z i-c i))/a)) :
    R*(∏ i, s i/c i) ≤ Real.exp (-γ*d) := by
  have hh := (absorb_mass ha hc hs hz ht).2.1
  have hp : 0 ≤ ∏ i, s i/c i := prod_nonneg fun i _ ↦
    div_nonneg ((hc i).le.trans (hs i)) (hc i).le
  refine (mul_le_mul hR hh hp (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,sub_add_cancel]

#print axioms absorb_mass
#print axioms absorb_product
end
end KiwiLean.P6b.Spread
