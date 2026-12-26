import KiwiLean.S0009.WeightedEvents
import KiwiLean.S0009.PairSquare
import KiwiLean.S0009.CoinStop
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A finite second moment estimate at equally spaced sites.
Success at any one of the tested sites may include extra conditions
on the entire trajectory. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology
open Finset

def sitePotential (i j : ℕ) := 2*exp (-1)^(j-i)

lemma exp_inv_le : exp (-1) ≤ 1/2 := by
  rw [exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])

lemma sitePotential_drop (i j : ℕ) :
    0 ≤ sitePotential i j - sitePotential i (j+1) ∧
    (i ≤ j → exp (-1)^(j-i) ≤ sitePotential i j - sitePotential i (j+1)) := by
  unfold sitePotential
  rcases le_or_gt i j with h|h
  · rw [show j+1-i=j-i+1 by omega,pow_succ]
    have K := mul_le_mul_of_nonneg_left exp_inv_le (pow_pos (exp_pos (-1)) (j-i)).le
    exact ⟨by linarith [pow_pos (exp_pos (-1)) (j-i)],fun _ => by linarith⟩
  simp [Nat.sub_eq_zero_of_le h.le,Nat.sub_eq_zero_of_le h,Nat.not_le.mpr h]

lemma far_interference {x : ℝ} (p : 0 ≤ x) {N : ℕ} (u : (N:ℝ) ≤ x^2) :
    N*exp (-(x/8)) ≤ 256 := by
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),show x/8 = x/16+x/16 by ring,exp_add]
  have H := add_one_le_exp (x/16)
  nlinarith [sq_le_sq₀ (by positivity : 0 ≤ x/16) (exp_pos _).le |>.mpr
    (show x/16 ≤ exp (x/16) by linarith)]

lemma site_row {x : ℝ} (p : 0 ≤ x) {N : ℕ} (u : (N:ℝ) ≤ x^2) (i : ℕ) :
    (∑ j ∈ Finset.range N, exp (1-x) *
      (sitePotential i j - sitePotential i (j+1) + exp (-(x/8)))) ≤ exp (1-x)*258 := by
  rw [←mul_sum,sum_add_distrib,sum_range_sub',sum_const,card_range,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold sitePotential
  simp only [Nat.zero_sub,pow_zero]
  linarith [far_interference p u,pow_pos (exp_pos (-1)) (N-i)]

lemma site_square {x : ℝ} (p : 0 ≤ x) {N : ℕ} (u : (N:ℝ) ≤ x^2)
    {μ : Measure Word} [IsFiniteMeasure μ] {A : ℕ → Set Word}
    (pair : ∀ i j, i ≤ j → j < N → μ.real (A i ∩ A j) ≤
      exp (1-x)*(exp (-1)^(j-i)+exp (-(x/8)))) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, μ.real (A i ∩ A j)) ≤ 516*(N*exp (1-x)) := by
  apply (sum_ordered _ (fun i j => by rw [inter_comm (A i)])
    (G := fun i j => exp (1-x)*(sitePotential i j-sitePotential i (j+1)+exp (-(x/8))))
    (fun i j => mul_nonneg (exp_pos _).le (add_nonneg (sitePotential_drop i j).1 (exp_pos _).le))
    (fun i _ j hj h => (pair i j h (mem_range.mp hj)).trans
      (mul_le_mul_of_nonneg_left (add_le_add ((sitePotential_drop i j).2 h) le_rfl) (exp_pos _).le))).trans
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum
    (s := Finset.range N) (fun i _ => site_row p u i)) (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma site_lower {x c : ℝ} (p : 0 ≤ x) {N : ℕ} (u : (N:ℝ) ≤ x^2)
    {μ : Measure Word} [IsFiniteMeasure μ] {A : ℕ → Set Word} {U : Set Word}
    (sub : ∀ i < N, A i ⊆ U) (cp : 0 < c)
    (low : ∀ i < N, c*exp (1-x) ≤ μ.real (A i))
    (pair : ∀ i j, i ≤ j → j < N → μ.real (A i ∩ A j) ≤
      exp (1-x)*(exp (-1)^(j-i)+exp (-(x/8)))) :
    c^2/516*(N*exp (1-x)) ≤ μ.real U := by
  have E := weighted_events (μ := μ) (Finset.range N) (A := A) (fun i => word_meas _)
    (word_meas U) (fun i hi => sub i (mem_range.mp hi)) (fun _ => 1) (516/c)
  simp only [one_mul] at E
  have B := E.trans (add_le_add (site_square p u pair) le_rfl)
  have L := sum_le_sum (s := Finset.range N) fun i hi => low i (mem_range.mp hi)
  rw [sum_const,card_range,nsmul_eq_mul] at L
  have K := (mul_le_mul_of_nonneg_left L (show 0 ≤ 2*(516/c) by positivity)).trans B
  field_simp at K
  linarith

end KiwiLean.S0009
