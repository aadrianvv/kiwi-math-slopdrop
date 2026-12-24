module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact one-bit replacement before mixed-discriminant integration

These are the finite conditional expectation identities in (5).
Strictness is retained whenever a conditioning outcome has positive
weight and toggling the marked Bernoulli bit strictly increases the
test. There is no Poisson-process premise or conclusion here.
-/

namespace KiwiLean.R192.BernoulliReplacement

open scoped BigOperators

noncomputable section

def mean (p : ℝ) (f : Bool → ℝ) : ℝ := (1-p)*f false + p*f true

def indicator (b : Bool) : ℝ := if b then 1 else 0

theorem centered_identity (p : ℝ) (H : Bool → ℝ) :
    mean p (fun b => (indicator b-p)*H b) = p*(1-p)*(H true-H false) := by
  simp only [mean, indicator, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem replacement_identity (p : ℝ) (H : Bool → ℝ) :
    mean p (fun b => indicator b*H b) - p*mean p H = p*(1-p)*(H true-H false) := by
  simp only [mean, indicator, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem mean_replacement_le {p : ℝ} (pLo : 0 ≤ p) (pHi : p ≤ 1)
    (H : Bool → ℝ) (increases : H false ≤ H true) :
    p*mean p H ≤ mean p (fun b => indicator b*H b) := by
  have h : 0 ≤ p*(1-p)*(H true-H false) :=
    mul_nonneg (mul_nonneg pLo (sub_nonneg.mpr pHi)) (sub_nonneg.mpr increases)
  linarith only [replacement_identity p H, h]

theorem weighted_replacement_le {Ω : Type*} [Fintype Ω] {p : ℝ}
    (pLo : 0 ≤ p) (pHi : p ≤ 1) (weight : Ω → ℝ) (H : Ω → Bool → ℝ)
    (wNonneg : ∀ x, 0 ≤ weight x) (increases : ∀ x, H x false ≤ H x true) :
    ∑ x, weight x * (p * mean p (H x)) ≤
      ∑ x, weight x * mean p (fun b => indicator b * H x b) := by
  exact Finset.sum_le_sum (fun x _ =>
    mul_le_mul_of_nonneg_left (mean_replacement_le pLo pHi (H x) (increases x)) (wNonneg x))

theorem weighted_replacement_lt {Ω : Type*} [Fintype Ω] {p : ℝ}
    (pLo : 0 < p) (pHi : p < 1) (weight : Ω → ℝ) (H : Ω → Bool → ℝ)
    (wNonneg : ∀ x, 0 ≤ weight x) (increases : ∀ x, H x false ≤ H x true)
    (strict : ∃ x, 0 < weight x ∧ H x false < H x true) :
    ∑ x, weight x * (p * mean p (H x)) <
      ∑ x, weight x * mean p (fun b => indicator b * H x b) := by
  obtain ⟨x,wx,hx⟩ := strict
  have one : p * mean p (H x) < mean p (fun b => indicator b * H x b) := by
    have h : 0 < p*(1-p)*(H x true-H x false) :=
      mul_pos (mul_pos pLo (sub_pos.mpr pHi)) (sub_pos.mpr hx)
    linarith only [replacement_identity p (H x), h]
  exact Finset.sum_lt_sum (fun y _ =>
    mul_le_mul_of_nonneg_left (mean_replacement_le pLo.le pHi.le (H y) (increases y)) (wNonneg y))
    ⟨x,Finset.mem_univ x,mul_lt_mul_of_pos_left one wx⟩

end

end KiwiLean.R192.BernoulliReplacement
