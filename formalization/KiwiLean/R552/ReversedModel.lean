import KiwiLean.R552.ReferenceMass
import KiwiLean.R552.VacancyPinning
import KiwiLean.R552.FixedDefectGap
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Model values and counts in the scaled vacancy coordinate

We use the variable z with reference activity qd/z. This identifies
both the coefficient factor q⁻ʲ and the block series at t=√(z/q).
-/

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Nat
namespace KiwiLean.R552.Window
open Profile

variable {V : Type*} [Fintype V] (G : SimpleGraph V) {q d j : ℕ} {z : ℝ}

def rev (q d : ℕ) :=
  reversedScaled (realMatchingPolynomial G) (q*d) ((d ! : ℝ)^q)

def reference (q d : ℕ) := rev (blockGraph q d) q d

lemma coeff_rev (hj : j ≤ q*d) :
    (rev G q d).coeff j = normalizedCoeff q d j (matchingPolynomial G) / (q:ℝ)^j := by
  rw [rev,reversedScaled,coeff_C_mul,comp_C_mul_X_coeff,coeff_reflect,revAt_le hj,
    realMatchingPolynomial_eq_map,coeff_map,normalizedCoeff]
  simp only [Nat.cast_mul,Nat.coe_castRingHom,inv_pow,mul_pow,div_eq_mul_inv,mul_inv]
  ring

lemma competing_coefficient (hd : 0 < d) (hj : j ≤ q*d)
    (hv : matchingCount (blockGraph q d) (q*d-j) ≤ matchingCount G (q*d-j)) :
    (q.choose j:ℝ)/(q:ℝ)^j ≤ (rev G q d).coeff j := by
  classical
  rw [coeff_rev G hj]
  refine div_le_div_of_nonneg_right ((mass_lower hd q j).trans ?_) (by positivity)
  rw [← normalizedCoeff_block q d j hj,normalizedCoeff,normalizedCoeff,
    coeff_matchingPolynomial,← matchingCount_blockGraph]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv) (by positivity)) (by positivity)

lemma rev_value (hq : 0 < q) (hd : 0 < d) (hn : Fintype.card V = 2*q*d) (hz : 0 < z) :
    (rev G q d).eval z =
      (z/((q:ℝ)*d))^(q*d) * matchValue G ((q:ℝ)*d/z) / (d ! : ℝ)^q := by
  rw [rev,reversedScaled_eval (Nat.mul_pos hq hd) hz
    (realMatchingPolynomial_degree_le G (by rw [hn,Nat.mul_assoc])),Nat.cast_mul]
  rfl

lemma reference_size (q d : ℕ) : Fintype.card (BlockVertices q d) = 2*q*d := by
  simp only [BlockVertices,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  ring

lemma reference_value (hq : 0 < q) (hd : 0 < d) (hz : 0 < z) :
    (reference q d).eval z = series d (Real.sqrt (z/q)) ^ q := by
  have ht := Real.sqrt_pos.mpr (div_pos hz (show (0:ℝ) < q by exact_mod_cast hq))
  rw [reference,rev_value _ hq hd (reference_size q d) hz,← normalized_block hd q ht,
    normalized,Real.sq_sqrt (by positivity),← matchingPolynomial_blockGraph,value_matching,
    div_div_eq_mul_div,show (d:ℝ)*q/z = q*d/z by ring,div_div]

lemma model_gap (hq : 0 < q) (hd : 0 < d) (hn : Fintype.card V = 2*q*d) (hz : 0 < z) :
    Real.log ((reference q d).eval z) - Real.log ((rev G q d).eval z) =
      logDiscrepancy G q d ((q:ℝ)*d/z) := by
  have hp : 0 < (z/((q:ℝ)*d))^(q*d) := by positivity
  have hm := matchValue_pos G (show 0 ≤ (q:ℝ)*d/z by positivity)
  have hh := matchValue_pos (blockGraph q d) (show 0 ≤ (q:ℝ)*d/z by positivity)
  rw [reference,rev_value _ hq hd (reference_size q d) hz,rev_value G hq hd hn hz,
    Real.log_div (mul_pos hp hh).ne' (by positivity),Real.log_div (mul_pos hp hm).ne' (by positivity),
    Real.log_mul hp.ne' hh.ne',Real.log_mul hp.ne' hm.ne',logDiscrepancy]
  ring

#print axioms competing_coefficient
#print axioms reference_value
#print axioms model_gap
end KiwiLean.R552.Window
