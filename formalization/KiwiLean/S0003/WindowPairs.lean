import KiwiLean.S0003.WindowVariance
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A local pair budget and distant decorrelation control the lower tail.
The local budget includes coincidence pairs. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Real MeasureTheory
namespace Tail

variable {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : α → Set Ω} {s : Finset α}

lemma mesh_variance (h : ∀ i, MeasurableSet (A i))
    (near : α → α → Prop) [DecidableRel near] {C δ : ℝ} (hd : 0 ≤ δ)
    (close : ∀ i ∈ s, (∑ j ∈ s with near i j, P.real (A i ∩ A j)) ≤ C * P.real (A i))
    (far : ∀ i ∈ s, ∀ j ∈ s, ¬near i j →
      P.real (A i ∩ A j) ≤ (1+δ) * P.real (A i) * P.real (A j)) :
    P.real (noneHit A s) * (∑ i ∈ s, P.real (A i))^2 ≤
      C * (∑ i ∈ s, P.real (A i)) + δ * (∑ i ∈ s, P.real (A i))^2 := by
  let m := ∑ i ∈ s, P.real (A i)
  have row (i) (hi : i ∈ s) : (∑ j ∈ s, P.real (A i ∩ A j)) ≤
      C * P.real (A i) + (1+δ) * P.real (A i) * m := by
    refine le_trans ?_ (add_le_add (close i hi) (le_refl _))
    unfold m
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    by_cases H : near i j
    · rw [ite_eq_left H]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right H, zero_add]
    exact far i hi j hj H
  have K := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at K
  refine (empty_variance P h s).trans ?_
  exact (sub_le_sub K (le_refl _)).trans (le_of_eq (by unfold m; ring))

lemma mesh_left (h : ∀ i, MeasurableSet (A i))
    (near : α → α → Prop) [DecidableRel near] {C δ k t : ℝ} (hd : 0 ≤ δ)
    (close : ∀ i ∈ s, (∑ j ∈ s with near i j, P.real (A i ∩ A j)) ≤ C * P.real (A i))
    (far : ∀ i ∈ s, ∀ j ∈ s, ¬near i j →
      P.real (A i ∩ A j) ≤ (1+δ) * P.real (A i) * P.real (A j))
    (hc : 0 ≤ C) (hk : 0 < k) (hm : k * exp t ≤ ∑ i ∈ s, P.real (A i))
    {E : Set Ω} (miss : E ⊆ noneHit A s) :
    P.real E ≤ C / k * exp (-t) + δ := by
  let m := ∑ i ∈ s, P.real (A i)
  have mp : 0 < m := lt_of_lt_of_le (by positivity) hm
  refine (measureReal_mono miss).trans ((mul_le_mul_iff_left₀ (sq_pos_of_pos mp)).mp ?_)
  refine (mesh_variance h near hd close far).trans ?_
  have eq : C / k * exp (-t) * (k * exp t) = C := by
    rw [exp_neg]
    field_simp
  have B : C ≤ C / k * exp (-t) * m := eq.ge.trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  calc
    _ ≤ C / k * exp (-t) * m * m + δ * m ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right B mp.le) (le_refl _)
    _ = _ := by ring

end Tail
end KiwiLean.S0003
