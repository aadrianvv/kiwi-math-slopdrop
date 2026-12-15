module

public import KiwiLean.R400.FixedMajorantOddSeries
public import KiwiLean.R400.FixedMajorantTriangleCoefficients
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-!
# The exact angular boundary trace

Fourier inversion at each point of the circle is legitimate: the
signed coefficients are absolutely summable. Pair opposite frequencies,
discard the even ones, and identify the remaining positive frequencies
with the holomorphic odd inverse-square series.
-/

namespace KiwiLean.R400.FixedMajorantTriangleBoundary

open Set Filter MeasureTheory Complex AddCircle
open scoped Topology ComplexConjugate
open FixedMajorantOddSeries FixedMajorantTriangleCoefficients
noncomputable section

local instance period_pos : Fact (0 < (2*Real.pi:ℝ)) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

private theorem realCoeff_nonzero {n : ℤ} (hn : n ≠ 0) :
    fourierCoeff triangle n = ((2*((-1:ℝ)^n-1)/(Real.pi*(n:ℝ)^2):ℝ):ℂ) := by
  rw [triangle_coeff_nonzero hn]
  push_cast
  norm_num

private theorem realCoeff_conj (n : ℤ) :
    conj (fourierCoeff triangle n) = fourierCoeff triangle n := by
  by_cases hn : n = 0
  · rw [hn, triangle_coeff_zero, Complex.conj_ofReal]
  · rw [realCoeff_nonzero hn, Complex.conj_ofReal]

private theorem coeff_even : Function.Even (fourierCoeff triangle) := by
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [triangle_coeff_nonzero (neg_ne_zero.mpr hn), triangle_coeff_nonzero hn,
    Int.cast_neg, neg_pow_two, zpow_neg, ← inv_zpow, inv_neg, inv_one]

private theorem triangle_coeff_summable : Summable (fourierCoeff triangle) := by
  let base : ℤ → ℝ := fun n => (4/Real.pi)*(1/(n:ℝ)^2)
  let bound : ℤ → ℝ := fun n => if n = 0 then Real.pi else base n
  have baseSummable : Summable base :=
    ((Real.summable_one_div_int_pow (p:=2)).2 (by norm_num)).mul_left _
  have boundSummable : Summable bound := baseSummable.congr_cofinite <| by
    filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
    simp [bound, hn]
  apply Summable.of_norm_bounded boundSummable
  intro n
  by_cases hn : n = 0
  · simp [hn, bound, triangle_coeff_zero, Complex.norm_real]
  change ‖fourierCoeff triangle n‖ ≤ if n = 0 then Real.pi else (4/Real.pi)*(1/(n:ℝ)^2)
  rw [triangle_coeff_nonzero hn, ite_eq_right hn]
  have term : ‖(-1:ℂ)^n-1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_zpow, norm_neg, norm_one, one_zpow]
    norm_num
  rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_intCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, sq_abs]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  have p : 0 < Real.pi * (n:ℝ)^2 :=
    mul_pos Real.pi_pos (sq_pos_of_ne_zero (by exact_mod_cast hn))
  calc
    _ ≤ 4/(Real.pi*(n:ℝ)^2) := (div_le_div_iff_of_pos_right p).2 (by linarith)
    _ = _ := by ring

private def boundaryMode (q : ℂ) (n : ℤ) : ℝ :=
  (fourierCoeff triangle n * fourier n (q.arg : AddCircle (2*Real.pi))).re

private theorem boundaryMode_even (q : ℂ) : Function.Even (boundaryMode q) := by
  intro n
  unfold boundaryMode
  rw [coeff_even n, fourier_neg, ← realCoeff_conj n, ← map_mul, Complex.conj_re]
  rw [realCoeff_conj]

private theorem boundaryMode_zero (q : ℂ) : boundaryMode q 0 = Real.pi := by
  simp [boundaryMode, triangle_coeff_zero]

private theorem fourierEq_zpow {q : ℂ} (unit : ‖q‖=1) (n : ℤ) :
    fourier n (q.arg : AddCircle (2*Real.pi)) = q^n := by
  have qPhase : Complex.exp ((q.arg:ℂ)*Complex.I) = q := by
    simpa only [unit, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I q
  calc
    _ = Complex.exp ((n:ℂ)*((q.arg:ℂ)*Complex.I)) := by
      rw [fourier_coe_apply]
      congr 1
      push_cast
      field_simp [Real.pi_ne_zero]
    _ = _ := by rw [Complex.exp_int_mul, qPhase]

private theorem oddMode {q : ℂ} (unit : ‖q‖=1) (k : ℕ) :
    boundaryMode q ((oddIndex k:ℕ):ℤ) = (-4/Real.pi)*(waveTerm k q).re := by
  have positive : 0 < oddIndex k := by unfold oddIndex; omega
  have nz : ((oddIndex k:ℕ):ℤ) ≠ 0 := by exact_mod_cast positive.ne'
  have parity : Odd (((oddIndex k:ℕ):ℤ)) := by
    refine ⟨(k:ℤ), ?_⟩
    simp [oddIndex]
  rw [boundaryMode, triangle_coeff_nonzero nz, parity.neg_one_zpow, fourierEq_zpow unit]
  simp only [Int.cast_natCast, zpow_natCast]
  have formula :
      (2 * ((-1:ℂ)-1) / ((Real.pi:ℂ)*((oddIndex k:ℕ):ℂ)^2)) * q^(oddIndex k) =
        ((-4/Real.pi:ℝ):ℂ) * waveTerm k q := by
    unfold waveTerm
    push_cast
    ring
  rw [formula, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem evenMode (q : ℂ) (k : ℕ) :
    boundaryMode q ((2*k+2:ℕ):ℤ) = 0 := by
  have nz : ((2*k+2:ℕ):ℤ) ≠ 0 := by omega
  have parity : Even ((2*k+2:ℕ):ℤ) := by
    refine ⟨((k:ℤ)+1), ?_⟩
    push_cast
    ring
  rw [boundaryMode, triangle_coeff_nonzero nz, parity.neg_one_zpow]
  simp

/-- The angular term in the holomorphic W has the literal tent-shaped
boundary real part. The principal argument is in (−π,π], including the
endpoint at the antipode. -/
theorem oddSeries_triangle_boundary {q : ℂ} (unit : ‖q‖=1) :
    Real.pi - (8/Real.pi)*(oddSeries q).re = 2*|q.arg| := by
  have point := has_pointwise_sum_fourier_series_of_summable triangle_coeff_summable
    (q.arg : AddCircle (2*Real.pi))
  have sum : HasSum (boundaryMode q) (2*|q.arg|) := by
    change HasSum (fun n : ℤ => (fourierCoeff triangle n *
      fourier n (q.arg : AddCircle (2*Real.pi))).re) _
    simpa only [smul_eq_mul, Complex.reCLM_apply,
      triangle_coe (Complex.neg_pi_lt_arg q) (Complex.arg_le_pi q), triangleValue,
      Complex.ofReal_re] using Complex.reCLM.hasSum point
  let seq : ℕ → ℝ := fun k => boundaryMode q (((k+1:ℕ):ℤ))
  have seqSum : Summable seq := sum.summable.comp_injective (by
    intro i j h
    exact Nat.succ.inj (Int.ofNat_inj.1 h))
  have evenSum : Summable (fun k : ℕ => seq (2*k)) :=
    seqSum.comp_injective (by intro i j h; omega)
  have oddSum : Summable (fun k : ℕ => seq (2*k+1)) :=
    seqSum.comp_injective (by intro i j h; change 2*i+1 = 2*j+1 at h; omega)
  have evenEq (k : ℕ) : seq (2*k) = (-4/Real.pi)*(waveTerm k q).re := oddMode unit k
  have oddEq (k : ℕ) : seq (2*k+1) = 0 := by
    change boundaryMode q (((2*k+1+1:ℕ):ℤ)) = 0
    simpa only [show (2*k+1+1:ℕ)=2*k+2 by omega] using evenMode q k
  have positiveTsum : (∑' n : ℕ+, boundaryMode q ((n:ℕ):ℤ)) = ∑' k, seq k :=
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => boundaryMode q (n:ℤ))
  have waveRe : (∑' k, (waveTerm k q).re) = (oddSeries q).re :=
    (Complex.reCLM.hasSum (summable_waveTerm unit.le).hasSum).tsum_eq
  rw [← sum.tsum_eq, tsum_int_eq_zero_add_two_mul_tsum_pnat (boundaryMode_even q) sum.summable,
    boundaryMode_zero, positiveTsum, ← tsum_even_add_odd evenSum oddSum]
  simp only [evenEq, oddEq, tsum_zero, add_zero, tsum_mul_left, waveRe]
  ring

end
end KiwiLean.R400.FixedMajorantTriangleBoundary
