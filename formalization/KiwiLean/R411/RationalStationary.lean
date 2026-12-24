import KiwiLean.R411.PhaseSamples
import KiwiLean.R411.RationalJets

/-! # A comparison test for a whole interval of stationary points -/
namespace KiwiLean.R411.RationalJets
open Set Polynomial Polynomial.Chebyshev Alternation
open Spline (sigma)
variable {n k : ℕ} {x y τ B c e : ℝ} {F : ℝ → ℝ}

def amplitude (n : ℕ) (c : ℚ) : ℚ := max 1 (max (c*n) (0.7*(1+c*n)))

theorem amplitude_samples (hn : 0 < n) (hu : τ ≤ sigma n)
    (hf : JetClass n τ (-1) 1 F) {r : ℝ} {c : ℚ} (hr : |r| < (amplitude n c : ℝ)) :
    Samples (perturb n F r (-(c:ℝ))) n := by
  simp only [amplitude,Rat.cast_max,Rat.cast_one,Rat.cast_mul,Rat.cast_natCast,
    Rat.cast_add,lt_max_iff] at hr
  rcases hr with h|h|h
  · exact alternating hn (hf.mono hu) h _
  · exact root_samples hf h
  have hh : |r| < 0.7*(1+(c:ℝ)*n) := by simpa using h
  rcases le_total (c:ℝ) 0 with he|he
  · have hb := mul_nonpos_of_nonpos_of_nonneg he (Nat.cast_nonneg (α := ℝ) n)
    exact alternating hn (hf.mono hu) (by linarith) _
  exact phase_samples hf he hh

theorem stationary (hk : k+1 < n) (hu : τ ≤ sigma n)
    (hf : JetClass n τ (-1) 1 F) (hy : y ∈ Icc (-1:ℝ) 1)
    (hz : iteratedDeriv (k+1) F y = 0)
    {c : ℚ} (he : (derivative^[k] (T ℝ n)).eval y +
      -(c:ℝ)*(derivative^[k+1] (T ℝ n)).eval y = e)
    (hc : (derivative^[k+1] (T ℝ n)).eval y +
      -(c:ℝ)*(derivative^[k+1+1] (T ℝ n)).eval y = 0)
    (hb : 0 < B) (h1 : |e| ≤ (amplitude n c : ℝ)*B)
    (h2 : |e| *τ ≤ sigma n*B) :
    |iteratedDeriv k F y| ≤ B := by
  by_contra! h
  have hd := hb.trans h
  have hs : 0 < sigma n := by unfold sigma; positivity
  let r := e/iteratedDeriv k F y
  have hr : |r| = |e|/|iteratedDeriv k F y| := abs_div _ _
  have hr' : |r| * τ ≤ sigma n := by
    rw [hr,div_mul_eq_mul_div,div_le_iff₀ hd]
    exact h2.trans (mul_le_mul_of_nonneg_left h.le hs.le)
  have ha : 0 < (amplitude n c : ℝ) := by
    unfold amplitude
    rw [Rat.cast_max,Rat.cast_one]
    exact zero_lt_one.trans_le (le_max_left _ _)
  have hh := amplitude_samples (by omega) hu hf (r := r) (c := c) (by
    rw [hr,div_lt_iff₀ hd]
    exact h1.trans_lt (mul_lt_mul_of_pos_left h ha))
  apply excludes_double (k := k) hh (smooth_perturb (hf.mono hu) _ _) hk
    (top_comparison (by omega) hf hu hr' _) hy
  · rw [jet (hf.mono hu) (by omega),he]
    unfold r
    rw [div_mul_cancel₀ _ (abs_pos.mp hd),sub_self]
  rw [jet (hf.mono hu) (by omega),hc,hz,mul_zero,sub_zero]

#print axioms stationary
end KiwiLean.R411.RationalJets
