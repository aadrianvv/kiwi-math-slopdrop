module

public import KiwiLean.Audit1_1Shells
public import KiwiLean.Audit1_1Constants
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radius and phase calculations for the two shifted Fourier lattices. -/

@[expose] public section
namespace KiwiLean.Audit1_1

private theorem argument_ge_of_radius {n : ℕ} (hn : 9500 ≤ n) {ρ : ℝ}
    (hρ : 7/40 ≤ ρ) : 150 ≤ 2*Real.pi*Real.sqrt (2*((n:ℝ)+1/4))*ρ := by
  have hn' : (9500:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (137:ℝ) ≤ Real.sqrt (2*((n:ℝ)+1/4)) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith
  have hπ : (3.1415:ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hA : (0:ℝ) ≤ 2*Real.pi := by positivity
  calc
    (150:ℝ) ≤ 2*3.1415*137*(7/40) := by norm_num
    _ ≤ 2*Real.pi*Real.sqrt (2*((n:ℝ)+1/4))*ρ := by
      refine mul_le_mul ?_ hρ (by norm_num) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hπ (by norm_num)) hs (by norm_num) hA

/-- The quarter-shifted argument is in the uniform Hankel-bound range. -/
theorem quarter_argument_ge {n : ℕ} (hn : 9500 ≤ n) (a : ℤ×ℤ) :
    150 ≤ 2*Real.pi*Real.sqrt (2*((n:ℝ)+1/4))*quarterRadius a := by
  have h : (7/5:ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact argument_ge_of_radius hn (by linarith [quarterRadius_min a])

/-- The eighth-shifted argument is in the uniform Hankel-bound range. -/
theorem eighth_argument_ge {n : ℕ} (hn : 9500 ≤ n) (a : ℤ×ℤ) :
    150 ≤ 2*Real.pi*Real.sqrt (2*((n:ℝ)+1/4))*eighthRadius a := by
  have h : (7/5:ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact argument_ge_of_radius hn (by linarith [eighthRadius_min a])

/-- The dominant Fourier argument reduces to the phase used to choose the odd index. -/
theorem quarter_origin_argument (n : ℕ) :
    2*Real.pi*Real.sqrt (2*((n:ℝ)+1/4))*quarterRadius (0,0) =
      Real.pi*Real.sqrt ((n:ℝ)+1/4) := by
  rw [quarterRadius_origin, Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
  calc
    _ = (Real.sqrt 2 * Real.sqrt 2)/2 * (Real.pi*Real.sqrt ((n:ℝ)+1/4)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (by norm_num : 0 ≤ (2:ℝ))]; ring

/-- The exact off-power weight at the principal quarter-shifted frequency. -/
theorem quarter_origin_weight (j : ℕ) :
    (quarterRadius (0,0))^(-((j:ℝ)+3/2)) = closest j := by
  have hz : 0 ≤ z₂ := by unfold z₂; positivity
  have hz2 : z₂^2 = Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have hz4 : z₂^4 = 2 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, hz2, Real.sq_sqrt (by norm_num)]
  have hinv : (quarterRadius (0,0))⁻¹ = z₂^6 := by
    rw [quarterRadius_origin, show (6:ℕ) = 2+4 by decide, pow_add, hz2, hz4]
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    field_simp
    nlinarith only [h]
  rw [Real.rpow_neg_eq_inv_rpow, hinv, ← Real.rpow_natCast_mul hz 6,
    show ((6:ℕ):ℝ)*((j:ℝ)+3/2) = ((3*(2*j+3):ℕ):ℝ) by push_cast; ring,
    Real.rpow_natCast, closest]

/-- The lattice-shell bound uses the same scalar as the numerical comparison. -/
theorem quarter_off_prefactor_eq (j : ℕ) :
    8*(4/3:ℝ)^((j:ℝ)+3/2)*(1+1/((j:ℝ)+3/2-2)) = shell j := by
  have hz : 0 ≤ z₃ := by unfold z₃; positivity
  have hz2 : z₃^2 = (4/3:ℝ) := Real.sq_sqrt (by norm_num)
  rw [← hz2, ← Real.rpow_natCast_mul hz 2,
    show ((2:ℕ):ℝ)*((j:ℝ)+3/2) = ((2*j+3:ℕ):ℝ) by push_cast; ring,
    Real.rpow_natCast, shell,
    show (j:ℝ)+3/2-2 = (((2*j:ℕ):ℝ)-1)/2 by push_cast; ring,
    div_div_eq_mul_div, one_mul]

/-- Absolute summability and the actual shell constant at each needed index. -/
theorem quarter_shell_bound {j : ℕ} (hj : 1 ≤ j) :
    (Summable fun a : ℤ×ℤ => if a = (0,0) then 0 else (quarterRadius a)^(-((j:ℝ)+3/2))) ∧
    (∑' a : ℤ×ℤ, if a = (0,0) then 0 else (quarterRadius a)^(-((j:ℝ)+3/2))) ≤ shell j := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h := quarter_off_weight_bound (e := (j:ℝ)+3/2) (by linarith)
  rw [quarter_off_prefactor_eq] at h
  exact h

#print axioms quarter_argument_ge
#print axioms eighth_argument_ge
#print axioms quarter_origin_argument
#print axioms quarter_origin_weight
#print axioms quarter_off_prefactor_eq
#print axioms quarter_shell_bound

end KiwiLean.Audit1_1
