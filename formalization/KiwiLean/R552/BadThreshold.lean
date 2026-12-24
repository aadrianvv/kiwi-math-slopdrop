import KiwiLean.R552.PairFamilies
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# A uniform choice of the bad-vertex threshold

A finite dyadic average, pointwise in each load, supplies a common
threshold with small product and controlled exceptional count. The
constant is chosen before the graph and its vertex set.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High

def dyadic (e : ℝ) (i : ℕ) := e / 2^i

lemma dyadic_pos {e : ℝ} (he : 0 < e) (i : ℕ) : 0 < dyadic e i := by
  unfold dyadic
  positivity

lemma dyadic_anti {e : ℝ} (he : 0 < e) : Antitone (dyadic e) := by
  intro i j hij
  exact div_le_div_of_nonneg_left he.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)

private lemma dyadic_cost {e f : ℝ} (he : 0 < e) (hf : 0 ≤ f) (m : ℕ) :
    (∑ i ∈ range m, if dyadic e i < f then dyadic e i else 0) ≤ 2 * min e f := by
  induction m generalizing e with
  | zero => simp [he.le,hf]
  | succ m ih =>
    have hh (i : ℕ) : dyadic e (i+1) = dyadic (e/2) i := by
      unfold dyadic
      rw [pow_succ,← div_mul_eq_div_div,mul_comm]
    have h₀ : dyadic e 0 = e := by simp [dyadic]
    rw [sum_range_succ',h₀]
    simp_rw [hh]
    have ht := ih (e := e/2) (by positivity)
    by_cases h : e < f
    · rw [ite_eq_left h,min_eq_left h.le]
      linarith [min_le_left (e/2) f]
    · rw [ite_eq_right h,min_eq_right (le_of_not_gt h)]
      linarith [min_le_right (e/2) f]

variable {V : Type*} [Fintype V] {e A γ : ℝ}

def heavy (f : V → ℝ) (z : ℝ) := univ.filter fun a => z < f a

lemma heavy_cost (f : V → ℝ) (hf : ∀ a, 0 ≤ f a) (z : ℝ) :
    z * (heavy f z).card ≤ ∑ a, f a := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun a ha => (mem_filter.mp ha).2.le)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => hf a)

lemma total_heavy_cost (he : 0 < e) (f : V → ℝ) (hf : ∀ a, 0 ≤ f a) (m : ℕ) :
    (∑ i ∈ range m, dyadic e i * (heavy f (dyadic e i)).card) ≤
      2 * ∑ a, f a := by
  have hh (z : ℝ) : z * (heavy f z).card = ∑ a, if z < f a then z else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp_rw [hh]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun a _ =>
    (dyadic_cost he (hf a) m).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))

theorem exists_bad_constant (he : 0 < e) (hg : 0 < γ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {W : Type*} [Fintype W] (f : W → ℝ) {a : ℝ},
      0 < a → (∀ v, 0 ≤ f v) → (∑ v, f v) ≤ 2 * a →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ e ∧ ε * (heavy f ε).card ≤ γ*a ∧
          ((heavy f ε).card : ℝ) ≤ C*a := by
  obtain ⟨m,hm⟩ := exists_nat_gt (4/γ)
  have he' := dyadic_pos he m
  refine ⟨max 1 (2 / dyadic e m),le_max_left _ _,?_⟩
  intro W _ f a ha hf ht
  have hex : ∃ i ∈ range m, dyadic e i * (heavy f (dyadic e i)).card ≤ γ*a := by
    by_contra! h
    have hu := (sum_le_sum (s := range m) fun i hi => (h i hi).le).trans (total_heavy_cost he f hf m)
    rw [sum_const,card_range,nsmul_eq_mul] at hu
    have h₁ := mul_lt_mul_of_pos_right ((div_lt_iff₀ hg).mp hm) ha
    linarith
  obtain ⟨i,hi,hu⟩ := hex
  refine ⟨dyadic e i,dyadic_pos he i,
    (dyadic_anti he (Nat.zero_le i)).trans_eq (by simp [dyadic]),hu,?_⟩
  have hz := (mul_le_mul_of_nonneg_right (dyadic_anti he (mem_range.mp hi).le)
    (Nat.cast_nonneg (α := ℝ) (heavy f (dyadic e i)).card)).trans
      ((heavy_cost f hf _).trans ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ he',mul_comm]
  exact hz

#print axioms exists_bad_constant
end KiwiLean.R552.High
