module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import KiwiLean.R189.LatticeGaussianPoisson

@[expose] public section

/-!
# R189: normalized Gaussian mass and its second moment

Equation (1) makes the normalized mass θ_s(L)/s^h antitone: on the
dual side the width is 1/s, and each summand is monotone in the width.

To deduce (2), compare the right-hand derivative of any finite
Gaussian subsum with the envelope θ_s(L)·(t^h/s^h - 1). The omitted
summands can only increase for t ≥ s. The resulting uniform bound on
the nonnegative finite moment sums also proves summability, so this
argument needs no advance exchange of an infinite derivative and sum.

This chapter does not assert Gaussian mass contraction or a Seysen bound.
-/

namespace KiwiLean.R189.GaussianMoment

open Filter MeasureTheory Module Set
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeWindings
open KiwiLean.R189.LatticeGaussianPoisson
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- The nonnegative summand in the width convention of R189. -/
def gaussianWeight (s : ℝ) (x : E) : ℝ :=
  Real.exp (-(Real.pi / s ^ 2) * ‖x‖ ^ 2)

/-- The summand grows with the Gaussian width. -/
theorem gaussianWeight_mono_width (x : E) {s t : ℝ} (sPos : 0 < s) (ordered : s ≤ t) :
    gaussianWeight s x ≤ gaussianWeight t x := by
  have squared : s ^ 2 ≤ t ^ 2 := (sq_le_sq₀ sPos.le (sPos.le.trans ordered)).mpr ordered
  have precision : Real.pi / t ^ 2 ≤ Real.pi / s ^ 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (pow_pos sPos 2) squared
  unfold gaussianWeight
  exact Real.exp_le_exp.mpr (by
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right precision (sq_nonneg ‖x‖)))

/-- The derivative of one summand. The coefficient is kept outside the
moment factor to match the finite-sum comparison. -/
theorem hasDerivAt_gaussianWeight (x : E) {s : ℝ} (sPos : 0 < s) :
    HasDerivAt (fun t => gaussianWeight t x)
      ((2 * Real.pi / s ^ 3) * (‖x‖ ^ 2 * gaussianWeight s x)) s := by
  have hSq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s)
  have hPrec : HasDerivAt (fun t : ℝ => Real.pi / t ^ 2)
      ((0 * s ^ 2 - Real.pi * (2 * s)) / (s ^ 2) ^ 2) s :=
    (hasDerivAt_const s Real.pi).div hSq (pow_ne_zero _ sPos.ne')
  have hExp : HasDerivAt (fun t => gaussianWeight t x)
      (gaussianWeight s x * (-((0 * s ^ 2 - Real.pi * (2 * s)) / (s ^ 2) ^ 2) * ‖x‖ ^ 2)) s :=
    (hPrec.neg.mul_const (‖x‖ ^ 2)).exp
  convert hExp using 1
  field_simp [sPos.ne']
  ring

private theorem hasDerivAt_powerRatio (h : ℕ) {s : ℝ} (sPos : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ h / s ^ h) ((h : ℝ) / s) s := by
  convert (hasDerivAt_pow h s).div_const (s ^ h) using 1
  cases h with
  | zero => simp
  | succ h =>
      rw [Nat.add_sub_cancel, pow_succ]
      field_simp [sPos.ne', pow_ne_zero _ sPos.ne']

/-- Two differentiable functions touching from the right have ordered
derivatives when their function values are ordered to the right. -/
private theorem right_derivative_le {f g : ℝ → ℝ} {a b s : ℝ}
    (hf : HasDerivAt f a s) (hg : HasDerivAt g b s)
    (touches : f s = g s) (upper : ∀ t > s, f t ≤ g t) : a ≤ b := by
  have notIn : s ∉ Ioi s := self_notMem_Ioi
  have slopeF := (hasDerivWithinAt_iff_tendsto_slope' notIn).mp hf.hasDerivWithinAt
  have slopeG := (hasDerivWithinAt_iff_tendsto_slope' notIn).mp hg.hasDerivWithinAt
  refine le_of_tendsto_of_tendsto slopeF slopeG ?_
  filter_upwards [self_mem_nhdsWithin (a := s) (s := Ioi s)] with t ht
  rw [slope_def_field, slope_def_field, touches]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (upper t ht) _) (sub_nonneg.mpr ht.le)

/-- The centred Gaussian mass is exactly the sum of the width summands. -/
theorem theta_eq_tsum_weight (L : Submodule ℤ E) (s : ℝ) :
    theta L s 0 = ∑' x : L, gaussianWeight s (x : E) := by
  simp only [theta, shiftedGaussianMass, gaussianWeight, sub_zero]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem summable_gaussianWeight (L : Submodule ℤ E) [DiscreteTopology L]
    {s : ℝ} (sPos : 0 < s) :
    Summable fun x : L => gaussianWeight s (x : E) := by
  simpa only [gaussianWeight, sub_zero] using
    summable_shifted_gaussian L (div_pos Real.pi_pos (pow_pos sPos 2)) (0 : E)

theorem theta_mono_width (L : Submodule ℤ E) [DiscreteTopology L]
    {s t : ℝ} (sPos : 0 < s) (ordered : s ≤ t) : theta L s 0 ≤ theta L t 0 := by
  rw [theta_eq_tsum_weight, theta_eq_tsum_weight]
  exact Summable.tsum_le_tsum (fun x => gaussianWeight_mono_width (x : E) sPos ordered)
    (summable_gaussianWeight L sPos) (summable_gaussianWeight L (sPos.trans_le ordered))

/-- The integral dual is discrete because it is the integer span of the
real dual basis. This uses the genuine dual specification from (1). -/
theorem integralDual_discrete (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (integralDual L) := by
  let b := Free.chooseBasis ℤ L
  let : Finite (Free.ChooseBasisIndex ℤ L) := Module.Finite.finite_basis b
  let : Fintype (Free.ChooseBasisIndex ℤ L) := Fintype.ofFinite _
  rw [← dualAmbientBasis_span b]
  infer_instance

variable [MeasurableSpace E] [BorelSpace E]

/-- The normalized mass equals a positive constant times the dual
Gaussian mass at reciprocal width, so it is antitone. -/
theorem theta_normalized_antitone (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    AntitoneOn (fun s : ℝ => theta L s 0 / s ^ Module.finrank ℝ E) (Ioi 0) := by
  let : DiscreteTopology (integralDual L) := integralDual_discrete L
  have normalized (r : ℝ) (rPos : 0 < r) :
      theta L r 0 / r ^ Module.finrank ℝ E =
        theta (integralDual L) r⁻¹ 0 / ZLattice.covolume L := by
    rw [gaussian_poisson_eq_one L rPos]
    field_simp [pow_ne_zero _ rPos.ne', (ZLattice.covolume_pos L volume).ne']
  intro s sPos t tPos ordered
  change theta L t 0 / t ^ Module.finrank ℝ E ≤ theta L s 0 / s ^ Module.finrank ℝ E
  rw [normalized s sPos, normalized t tPos]
  exact div_le_div_of_nonneg_right
    (theta_mono_width (integralDual L) (inv_pos.mpr tPos) ((inv_le_inv₀ tPos sPos).mpr ordered))
    (ZLattice.covolume_pos L volume).le

/-- Monotonicity of the normalized mass gives the finite-increment
envelope used in the moment bound. -/
theorem theta_upper_by_width_ratio (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s t : ℝ} (sPos : 0 < s) (ordered : s ≤ t) :
    theta L t 0 ≤ (t ^ Module.finrank ℝ E / s ^ Module.finrank ℝ E) * theta L s 0 := by
  have tPos : 0 < t := sPos.trans_le ordered
  have normalized := theta_normalized_antitone L sPos tPos ordered
  calc
    _ ≤ (theta L s 0 / s ^ Module.finrank ℝ E) * t ^ Module.finrank ℝ E :=
      (div_le_iff₀ (pow_pos tPos _)).mp normalized
    _ = _ := by ring

/-- The exact second moment bound (2) for every finite subset. Only
finite sums are differentiated. -/
theorem finite_gaussian_second_moment_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {s : ℝ} (sPos : 0 < s) (F : Finset L) :
    (∑ x ∈ F, ‖(x : E)‖ ^ 2 * gaussianWeight s (x : E)) ≤
      ((Module.finrank ℝ E : ℝ) * s ^ 2 / (2 * Real.pi)) * theta L s 0 := by
  let h := Module.finrank ℝ E
  let finiteMass (t : ℝ) := ∑ x ∈ F, gaussianWeight t (x : E)
  let delta (t : ℝ) := finiteMass t - finiteMass s
  let envelope (t : ℝ) := (t ^ h / s ^ h - 1) * theta L s 0
  let moment := ∑ x ∈ F, ‖(x : E)‖ ^ 2 * gaussianWeight s (x : E)
  let factor := 2 * Real.pi / s ^ 3
  have sameAtS : delta s = envelope s := by
    simp [delta, envelope, div_self (pow_ne_zero h sPos.ne')]
  have deltaBound {t : ℝ} (ht : s < t) :
      delta t ≤ theta L t 0 - theta L s 0 := by
    have sumsT := summable_gaussianWeight L (sPos.trans ht)
    have sumsS := summable_gaussianWeight L sPos
    have diffSummable := sumsT.sub sumsS
    calc
      _ = ∑ x ∈ F, (gaussianWeight t (x : E) - gaussianWeight s (x : E)) :=
        by simp only [delta, finiteMass, Finset.sum_sub_distrib]
      _ ≤ ∑' x : L, (gaussianWeight t (x : E) - gaussianWeight s (x : E)) :=
        diffSummable.sum_le_tsum F (fun x _ => sub_nonneg.mpr (gaussianWeight_mono_width
          (x : E) sPos ht.le))
      _ = _ := by rw [sumsT.tsum_sub sumsS, theta_eq_tsum_weight, theta_eq_tsum_weight]
  have upper (t : ℝ) (ht : s < t) : delta t ≤ envelope t := by
    have whole := theta_upper_by_width_ratio L sPos ht.le
    have difference := deltaBound ht
    dsimp only [envelope, h]
    nlinarith
  have partialDeriv : HasDerivAt finiteMass (factor * moment) s := by
    have finiteDeriv := HasDerivAt.fun_sum (u := F)
      (fun x _ => hasDerivAt_gaussianWeight (x : E) sPos)
    rw [← Finset.mul_sum] at finiteDeriv
    exact finiteDeriv
  have deltaDeriv : HasDerivAt delta (factor * moment) s := partialDeriv.sub_const _
  have envelopeDeriv : HasDerivAt envelope (((h : ℝ) / s) * theta L s 0) s :=
    ((hasDerivAt_powerRatio h sPos).sub_const 1).mul_const (theta L s 0)
  have derivativeBound := right_derivative_le deltaDeriv envelopeDeriv sameAtS upper
  have factorPos : 0 < factor := div_pos Real.two_pi_pos (pow_pos sPos 3)
  change moment ≤ _
  calc
    _ ≤ (((h : ℝ) / s) * theta L s 0) / factor :=
      (le_div_iff₀ factorPos).mpr (by simpa only [mul_comm moment] using derivativeBound)
    _ = _ := by
      dsimp only [h, factor]
      field_simp [sPos.ne', Real.pi_ne_zero]

/-- The full Gaussian second moment is summable and obeys the exact
inequality (2), with no differentiability assumption on an infinite sum. -/
theorem gaussian_second_moment_bound (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {s : ℝ} (sPos : 0 < s) :
    (Summable fun x : L => ‖(x : E)‖ ^ 2 * gaussianWeight s (x : E)) ∧
      (∑' x : L, ‖(x : E)‖ ^ 2 * gaussianWeight s (x : E)) ≤
        ((Module.finrank ℝ E : ℝ) * s ^ 2 / (2 * Real.pi)) * theta L s 0 := by
  have termsNonnegative : 0 ≤ fun x : L => ‖(x : E)‖ ^ 2 * gaussianWeight s (x : E) :=
    fun x => mul_nonneg (sq_nonneg ‖(x : E)‖) (Real.exp_nonneg _)
  have bound := finite_gaussian_second_moment_le L sPos
  exact ⟨summable_of_sum_le termsNonnegative bound, Real.tsum_le_of_sum_le termsNonnegative bound⟩

/-- Equation (2) in the source's original Gaussian-summand notation. -/
theorem gaussian_second_moment_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {s : ℝ} (sPos : 0 < s) :
    (∑' x : L, ‖(x : E)‖ ^ 2 * Real.exp (-(Real.pi / s ^ 2) * ‖(x : E)‖ ^ 2)) ≤
      ((Module.finrank ℝ E : ℝ) * s ^ 2 / (2 * Real.pi)) * theta L s 0 :=
  (gaussian_second_moment_bound L sPos).2

/-- Actual termwise differentiation of the centred Gaussian mass.
On the width interval (s/2, 2s), the derivative prefactor is bounded by
its value at s/2 and each Gaussian weight by its value at 2s. The
summable moment bound at 2s is thus a common derivative majorant.
The preceding proof of (2) did not presuppose this exchange. -/
theorem hasDerivAt_theta_origin (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {s : ℝ} (sPos : 0 < s) :
    HasDerivAt (fun t => theta L t 0)
      ((2 * Real.pi / s ^ 3) * ∑' x : L, ‖(x : E)‖ ^ 2 * gaussianWeight s (x : E)) s := by
  let g (x : L) (t : ℝ) := gaussianWeight t (x : E)
  let d (x : L) (t : ℝ) := (2 * Real.pi / t ^ 3) * (‖(x : E)‖ ^ 2 * g x t)
  let bound (x : L) := (2 * Real.pi / (s / 2) ^ 3) *
    (‖(x : E)‖ ^ 2 * g x (2 * s))
  have window : s ∈ Ioo (s / 2) (2 * s) := ⟨by linarith, by linarith⟩
  have boundSummable : Summable bound :=
    ((gaussian_second_moment_bound L (show 0 < 2 * s by positivity)).1).mul_left _
  have derivatives (x : L) (t : ℝ) (ht : t ∈ Ioo (s / 2) (2 * s)) :
      HasDerivAt (g x) (d x t) t :=
    hasDerivAt_gaussianWeight (x : E) ((half_pos sPos).trans ht.1)
  have dominates (x : L) (t : ℝ) (ht : t ∈ Ioo (s / 2) (2 * s)) : ‖d x t‖ ≤ bound x := by
    have tPos : 0 < t := (half_pos sPos).trans ht.1
    have prefixNonneg : 0 ≤ 2 * Real.pi / t ^ 3 :=
      div_nonneg Real.two_pi_pos.le (pow_pos tPos 3).le
    have boundPrefix : 2 * Real.pi / t ^ 3 ≤ 2 * Real.pi / (s / 2) ^ 3 :=
      div_le_div_of_nonneg_left Real.two_pi_pos.le (pow_pos (half_pos sPos) 3)
        (pow_le_pow_left₀ (half_pos sPos).le ht.1.le 3)
    have termNonneg : 0 ≤ ‖(x : E)‖ ^ 2 * g x t :=
      mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
    have termLe : ‖(x : E)‖ ^ 2 * g x t ≤ ‖(x : E)‖ ^ 2 * g x (2 * s) :=
      mul_le_mul_of_nonneg_left (gaussianWeight_mono_width (x : E) tPos ht.2.le) (sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg prefixNonneg termNonneg : 0 ≤ d x t)]
    exact mul_le_mul boundPrefix termLe termNonneg
      (div_nonneg Real.two_pi_pos.le (pow_pos (half_pos sPos) 3).le)
  have exchanged := hasDerivAt_tsum_of_isPreconnected boundSummable isOpen_Ioo
    isPreconnected_Ioo derivatives dominates window (summable_gaussianWeight L sPos) window
  simpa only [theta_eq_tsum_weight, g, d, tsum_mul_left] using exchanged

end
end KiwiLean.R189.GaussianMoment
