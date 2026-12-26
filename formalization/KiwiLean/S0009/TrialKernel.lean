import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries

/-! The integral test as a weighted trial sum. The two-time Gaussian
penalty, multiplied by the later weight, telescopes at short separations
even across arbitrary upward jumps of the level. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real
open scoped Topology

def price (x : ℝ) : ℝ := exp (-(x^2)/2)/x^3
def weight (n : ℕ) (x : ℝ) : ℝ := x^2/n
def term (a : ℕ → ℝ) (n : ℕ) : ℝ := exp (-(a n)^2/2)/(n*a n)
def penalty (m n : ℕ) (x : ℝ) : ℝ := x^2*((n:ℝ)-m)/n

lemma price_pos {x : ℝ} (p : 0 < x) : 0 < price x := by unfold price;positivity
lemma weight_nonneg (n : ℕ) (x : ℝ) : 0 ≤ weight n x := by unfold weight;positivity
lemma term_nonneg {a : ℕ → ℝ} (n : ℕ) (p : 0 ≤ a n) : 0 ≤ term a n := by
  unfold term;positivity

lemma weighting (a : ℕ → ℝ) (n : ℕ) :
    weight n (a n)*price (a n) = term a n := by
  unfold weight price term
  by_cases e : n = 0
  · simp [e]
  by_cases h : a n = 0
  · simp [h]
  field_simp

lemma penalty_step {m n : ℕ} (p : 0 < m) (q : m ≤ n) {x y : ℝ} (xp : 0 ≤ x) (le : x ≤ y) :
    y^2*m/(n*(n+1:ℝ)) ≤ penalty m (n+1) y - penalty m n x := by
  have n0 : 0 < (n:ℝ) := by exact_mod_cast p.trans_le q
  have nm : (m:ℝ) ≤ n := by exact_mod_cast q
  have h : penalty m n x ≤ penalty m n y := by
    unfold penalty
    gcongr
  apply le_trans _ (sub_le_sub_left h _)
  unfold penalty
  push_cast
  field_simp
  exact le_of_eq (by ring)

lemma exp_gap (a b : ℝ) :
    (b-a)*exp (-b) ≤ exp (-a)-exp (-b) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos (-b)).le
  rw [←exp_add,show b-a+ -b = -a by ring] at h
  linarith

lemma short_penalty {m n : ℕ} (p : 0 < m) (q : m ≤ n) (b : n < 2*m)
    {x y c : ℝ} (xp : 0 ≤ x) (le : x ≤ y) (cp : 0 < c) :
    weight (n+1) y * exp (-(c*penalty m (n+1) y)) ≤
      2/c * (exp (-(c*penalty m n x)) - exp (-(c*penalty m (n+1) y))) := by
  have n0 : 0 < (n:ℝ) := by exact_mod_cast p.trans_le q
  have nm : (n:ℝ) < 2*m := by exact_mod_cast b
  have h : weight (n+1) y ≤ 2*(penalty m (n+1) y - penalty m n x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (penalty_step p q xp le) (by norm_num))
    unfold weight
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right nm.le (sq_nonneg y)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_gap _ _) (by positivity : 0 ≤ 2/c))
  rw [← mul_assoc,←mul_sub,←mul_assoc,div_mul_cancel₀ _ cp.ne']
  exact mul_le_mul_of_nonneg_right h (exp_pos _).le

end KiwiLean.S0009
