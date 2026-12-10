module

public import KiwiLean.Audit1_1Arguments
public import KiwiLean.Audit1_1DiskBounds
public import KiwiLean.Audit1_1Envelope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The shifted disk-transform identities imply all the moment estimates used
in the coefficient comparison, with the finite Fourier weights made explicit. -/

@[expose] public section
namespace KiwiLean.Audit1_1

/-- The two shifted-lattice representations needed for the literal triangular moments. -/
structure TriangularDiskExpansions : Prop where
  quarter : ∀ j n : ℕ, 1 ≤ j → j ≤ 4 → 9500 ≤ n →
    triangularMoment (-1) j n =
      ((∑' a : ℤ×ℤ, (-1:ℝ)^(a.1+a.2)*
        (diskTransform j n (quarterRadius a)/2^(j+1)) : ℝ) : ℂ)
  eighth : ∀ n : ℕ, 9500 ≤ n →
    triangularMoment Complex.I 1 n =
      ∑' a : ℤ×ℤ, imagWeight a * ((diskTransform 1 n (eighthRadius a)/8 : ℝ) : ℂ)

private theorem signed_term_bound (H : HankelRealRemainder realBesselJ) {j n : ℕ}
    (hj : 1 ≤ j) (hj' : j ≤ 4) (hn : 9500 ≤ n) (a : ℤ×ℤ) :
    |(-1:ℝ)^(a.1+a.2)*(diskTransform j n (quarterRadius a)/2^(j+1))| ≤
      (1.1*fourierC j*momentScale n (2*j+1))*(quarterRadius a)^(-((j:ℝ)+3/2)) := by
  simp only [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  exact signed_disk_bound H hj hj' (quarterRadius_pos a) (quarter_argument_ge hn a)

private theorem triangular_neg_bound (P : TriangularDiskExpansions)
    (H : HankelRealRemainder realBesselJ) {j n : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hn : 9500 ≤ n) :
    ‖triangularMoment (-1) j n‖ ≤
      (if j=1 then 3 else if j=2 then 1.6 else 2.2)*momentScale n (2*j+1) := by
  have h4 : j ≤ 4 := hj'.trans (by decide)
  rw [P.quarter j n hj h4 hn, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨hw,hws⟩ := quarter_shell_bound hj
  apply minus_one_envelope hj hj' (momentScale_nonneg n (2*j+1)) hw hws
  · simpa only [quarter_origin_weight] using signed_term_bound H hj h4 hn (0,0)
  · intro a _
    exact signed_term_bound H hj h4 hn a

private theorem triangular_imag_bound (P : TriangularDiskExpansions)
    (H : HankelRealRemainder realBesselJ) {n : ℕ} (hn : 9500 ≤ n) :
    ‖triangularMoment Complex.I 1 n‖ ≤ 30*momentScale n 3 := by
  rw [P.eighth n hn]
  obtain ⟨hw,hws⟩ := odd_eighth_weight_bound
  apply imaginary_envelope (momentScale_nonneg n 3) hw hws
  intro a
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |diskTransform 1 n (eighthRadius a)/8| := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (norm_imagWeight_le_one a) (abs_nonneg _)
    _ ≤ _ := imag_disk_bound H (eighthRadius_pos a) (eighth_argument_ge hn a)

private theorem triangular_fourth_lower (P : TriangularDiskExpansions)
    (H : HankelRealRemainder realBesselJ) {n : ℕ} (hn : 9500 ≤ n)
    (hcos : (99/100:ℝ) ≤ Real.cos (Real.pi*Real.sqrt ((n:ℝ)+1/4)-11*Real.pi/4)) :
    (43/10000)*momentScale n 9 ≤ (triangularMoment (-1) 4 n).re/576 := by
  rw [P.quarter 4 n (by decide) (by decide) hn, Complex.ofReal_re]
  let phase := Real.cos (Real.pi*Real.sqrt ((n:ℝ)+1/4)-11*Real.pi/4)
  let C := fourierC 4*momentScale n 9*closest 4
  have hphase : 0.99 ≤ phase := by
    rw [show (0.99:ℝ) = 99/100 by norm_num]
    exact hcos
  have hC : 0 ≤ C := by
    unfold C
    exact mul_nonneg (mul_nonneg (fourierC_pos 4).le (momentScale_nonneg n 9)) (closest_pos 4).le
  obtain ⟨hw,hws⟩ := quarter_shell_bound (j:=4) (by decide)
  obtain ⟨E,hE,he⟩ := signed_disk_error H (j:=4) (n:=n) (ρ:=quarterRadius (0,0))
    (by decide) (by decide) (quarterRadius_pos (0,0)) (quarter_argument_ge hn (0,0))
  have harg : hankelPhase (4+1) (diskArgument n (quarterRadius (0,0))) =
      Real.pi*Real.sqrt ((n:ℝ)+1/4)-11*Real.pi/4 := by
    rw [hankelPhase, diskArgument, quarter_origin_argument]
    norm_num
    ring
  have hf : diskTransform 4 n (quarterRadius (0,0))/2^(4+1) = C*(phase+E) := by
    rw [he, quarter_origin_weight, harg]
  have hmain :
      |(-1:ℝ)^(((0,0):ℤ×ℤ).1+((0,0):ℤ×ℤ).2)*
          (diskTransform 4 n (quarterRadius (0,0))/2^(4+1))-C*phase| ≤ 0.1*C := by
    simp only [zero_add, zpow_zero, one_mul]
    rw [hf, show C*(phase+E)-C*phase = C*E by ring, abs_mul, abs_of_nonneg hC]
    have h := mul_le_mul_of_nonneg_left hE.le hC
    rw [show (0.1:ℝ) = 1/10 by norm_num]
    simpa only [mul_comm C] using h
  rw [show (43/10000:ℝ) = 0.0043 by norm_num]
  exact fourth_envelope (momentScale_nonneg n 9) hphase hw hws hmain
    (fun a _ => signed_term_bound H (by decide) (by decide) hn a)

/-- Under the two disk expansions and the stated Hankel remainder,
all source moment bounds follow with the exact numerical cutoffs. -/
theorem poissonMomentBounds_of_expansions
    (P : TriangularDiskExpansions) (H : HankelRealRemainder realBesselJ) : PoissonMomentBounds := by
  refine ⟨?_, ?_, ?_, fun _ hn => triangular_imag_bound P H hn,
    fun _ hn hcos => triangular_fourth_lower P H hn hcos⟩
  · intro n hn
    simpa using triangular_neg_bound P H (j:=1) (by decide) (by decide) hn
  · intro n hn
    rw [show (8/5:ℝ) = 1.6 by norm_num]
    simpa using triangular_neg_bound P H (j:=2) (by decide) (by decide) hn
  · intro n hn
    rw [show (11/5:ℝ) = 2.2 by norm_num]
    simpa using triangular_neg_bound P H (j:=3) (by decide) (by decide) hn

#print axioms poissonMomentBounds_of_expansions

end KiwiLean.Audit1_1
