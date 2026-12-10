module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases

/-! Numerical comparisons after the shifted Poisson and Hankel bounds.
Integer powers of positive fourth and square roots represent the half-integral
frequency exponents, with no floating-point evaluations. -/

@[expose] public section
namespace KiwiLean.Audit1_1
open Real

noncomputable def z₂ : ℝ := √(√2)
noncomputable def z₃ : ℝ := √(4/3)
noncomputable def fourierC (j : ℕ) : ℝ :=
  (j.factorial:ℝ) * z₂^(2*j+1) / (2^(j+1)*π^(j+1))
noncomputable def closest (j : ℕ) : ℝ := z₂^(3*(2*j+3))
noncomputable def shell (j : ℕ) : ℝ :=
  8*z₃^(2*j+3)*(1+2/(((2*j:ℕ):ℝ)-1))

private theorem z₂_bounds : (1.18920:ℝ) ≤ z₂ ∧ z₂ ≤ 1.18921 := by
  unfold z₂
  constructor
  · apply (le_sqrt (by norm_num) (sqrt_nonneg _)).2
    apply (le_sqrt (by positivity) (by norm_num)).2
    norm_num
  · apply (sqrt_le_iff.mpr ⟨by norm_num,?_⟩)
    apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    norm_num

private theorem z₃_upper : z₃ ≤ 1.15471 := by
  apply sqrt_le_iff.mpr ⟨by norm_num,?_⟩
  norm_num

theorem fourierC_pos (j : ℕ) : 0 < fourierC j := by
  unfold fourierC z₂
  positivity

theorem closest_pos (j : ℕ) : 0 < closest j := by
  unfold closest z₂
  positivity

private noncomputable def cUpper (j : ℕ) : ℝ :=
  j.factorial * (1.18921:ℝ)^(2*j+1) / (2^(j+1)*(3.1415:ℝ)^(j+1))
private noncomputable def cLower (j : ℕ) : ℝ :=
  j.factorial * (1.18920:ℝ)^(2*j+1) / (2^(j+1)*(3.1416:ℝ)^(j+1))
private noncomputable def shellUpper (j : ℕ) : ℝ :=
  8*(1.15471:ℝ)^(2*j+3)*(1+2/((2*j:ℕ)-1:ℝ))

private theorem c_le_upper (j : ℕ) : fourierC j ≤ cUpper j := by
  unfold fourierC cUpper
  have hz : 0 ≤ z₂ := (by unfold z₂; positivity)
  gcongr
  · exact z₂_bounds.2
  · exact pi_gt_d4.le

private theorem lower_le_c (j : ℕ) : cLower j ≤ fourierC j := by
  unfold fourierC cLower
  have hz : 0 ≤ z₂ := (by unfold z₂; positivity)
  gcongr
  · exact z₂_bounds.1
  · exact pi_lt_d4.le

private theorem shell_le_upper {j : ℕ} (hj : 1 ≤ j) : shell j ≤ shellUpper j := by
  unfold shell shellUpper
  have hh : (1:ℝ) < ((2*j:ℕ):ℝ) := by exact_mod_cast (show 1 < 2*j by omega)
  have h : (0:ℝ) < ((2*j:ℕ):ℝ)-1 := sub_pos.mpr hh
  have hz : 0 ≤ z₃ := Real.sqrt_nonneg _
  gcongr
  exact z₃_upper

theorem minus_one_prefactor {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    1.1*fourierC j*(closest j+shell j) ≤
      (if j=1 then 3 else if j=2 then 1.6 else 2.2) := by
  have hcl : closest j ≤ (1.18921:ℝ)^(3*(2*j+3)) :=
    pow_le_pow_left₀ (by unfold z₂; positivity) z₂_bounds.2 _
  have hs := shell_le_upper hj
  have hcu := c_le_upper j
  have hpos : 0 ≤ (1.18921:ℝ)^(3*(2*j+3)) + shellUpper j := by
    unfold shellUpper
    have : (1:ℝ) ≤ ((2*j:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*j by omega)
    positivity
  calc
    _ ≤ 1.1*fourierC j*((1.18921:ℝ)^(3*(2*j+3))+shellUpper j) :=
      mul_le_mul_of_nonneg_left (add_le_add hcl hs) (mul_nonneg (by norm_num) (fourierC_pos _).le)
    _ ≤ 1.1*cUpper j*((1.18921:ℝ)^(3*(2*j+3))+shellUpper j) := by gcongr
    _ ≤ _ := by interval_cases j <;> norm_num [cUpper,shellUpper,Nat.factorial]

theorem fourth_shell : shell 4 ≤ 0.165 * closest 4 := by
  have hs := shell_le_upper (j:=4) (by decide)
  have hl : (1.18920:ℝ)^(3*(2*4+3)) ≤ closest 4 :=
    pow_le_pow_left₀ (by norm_num) z₂_bounds.1 _
  calc
    _ ≤ shellUpper 4 := hs
    _ ≤ 0.165*(1.18920:ℝ)^(3*(2*4+3)) := by norm_num [shellUpper]
    _ ≤ _ := by gcongr

theorem fourth_main : (0.0061:ℝ) ≤ fourierC 4*closest 4/576 := by
  calc
    _ ≤ cLower 4*(1.18920:ℝ)^(3*(2*4+3))/576 := by norm_num [cLower,Nat.factorial]
    _ ≤ _ := by
      unfold closest
      have hc := (fourierC_pos 4).le
      gcongr
      · exact lower_le_c 4
      · exact z₂_bounds.1

theorem imag_prefactor :
    1.1*(32*34)*z₂^3/(8*π^2) ≤ 30 := by
  calc
    _ ≤ 1.1*(32*34)*(1.18921:ℝ)^3/(8*3.1415^2) := by
      have hz : 0 ≤ z₂ := Real.sqrt_nonneg _
      gcongr
      · exact z₂_bounds.2
      · exact pi_gt_d4.le
    _ ≤ 30 := by norm_num

#print axioms minus_one_prefactor
#print axioms fourth_main
#print axioms fourth_shell
#print axioms imag_prefactor
end KiwiLean.Audit1_1
