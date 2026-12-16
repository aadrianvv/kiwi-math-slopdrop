module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import KiwiLean.R189.CoordinatePoisson
public import KiwiLean.R189.LatticeWindings

@[expose] public section

/-!
# R189: Gaussian Fourier coefficients in a lattice basis

The integer grid yields the actual lattice in basis coordinates, its
frequencies yield the actual integral dual, and the coordinate Jacobian
is the reciprocal of Mathlib's covolume. We use Mathlib's finite-dimensional
Gaussian Fourier transform, not the one-dimensional theta identity.
The final two theorems prove (1) and the maximum at zero for genuine
Euclidean lattices, with no supplied convergence or Fourier hypotheses.
-/

namespace KiwiLean.R189.LatticeGaussianPoisson

open Function LinearMap MeasureTheory Module Set TopologicalSpace
open KiwiLean.R189.CoordinatePoisson KiwiLean.R189.MatchedProjection
open KiwiLean.R189.LatticeWindings
open scoped ENNReal FourierTransform InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem phase_eq_exp (n : ι → ℤ) (x : ι → ℝ) :
    phase n x = Complex.exp
      (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * x i : ℝ) : ℂ)) := by
  change (∏ i, fourier (n i) (x i : UnitAddCircle)) = _
  simp only [fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_one, div_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ambientInnerNondegenerate : (innerₗ E).Nondegenerate :=
  ⟨fun _ h => inner_self_eq_zero.mp (h _), fun _ h => inner_self_eq_zero.mp (h _)⟩

/-- The basis dual to a real extension of an integer lattice basis. -/
def dualAmbientBasis {L : Submodule ℤ E} [FiniteDimensional ℝ E]
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L) : Basis ι ℝ E := by
  classical
  exact BilinForm.dualBasis (innerₗ E) ambientInnerNondegenerate (b.ofZLatticeBasis ℝ)

variable [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- The actual map from the Euclidean vector to its real basis coordinates. -/
def realCoordinates (b : Basis ι ℤ L) : E ≃L[ℝ] (ι → ℝ) :=
  (b.ofZLatticeBasis ℝ).equivFun.toContinuousLinearEquiv

/-- The inverse coordinate map sends the integer grid to the actual lattice. -/
theorem inverseCoordinates_integerCast (b : Basis ι ℤ L) (n : ι → ℤ) :
    (realCoordinates b).symm (integerCast n) = (b.equivFun.symm n : E) := by
  apply (realCoordinates b).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext i
  have asCoordinates := congrFun (b.equivFun.apply_symm_apply n) i
  change (n i : ℝ) = (b.ofZLatticeBasis ℝ).repr (b.equivFun.symm n : E) i
  rw [b.ofZLatticeBasis_repr_apply ℝ L]
  exact_mod_cast asCoordinates.symm

theorem dualAmbientBasis_span (b : Basis ι ℤ L) :
    Submodule.span ℤ (Set.range (dualAmbientBasis b)) = integralDual L := by
  classical
  calc
    _ = integralDual (Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ))) :=
      (BilinForm.dualSubmodule_span_of_basis (innerₗ E) ambientInnerNondegenerate
        (b.ofZLatticeBasis ℝ)).symm
    _ = _ := congrArg integralDual (b.ofZLatticeBasis_span ℝ)

/-- The integer frequency n corresponds to the actual integral dual point
with dual-basis coordinates n. -/
def dualCoordinates (b : Basis ι ℤ L) : (ι → ℤ) ≃ₗ[ℤ] integralDual L :=
  ((dualAmbientBasis b).restrictScalars ℤ).equivFun.symm.trans
    (LinearEquiv.ofEq _ _ (dualAmbientBasis_span b))

theorem dual_pairing_basis (b : Basis ι ℤ L) (n : ι → ℤ) (i : ι) :
    ⟪(dualCoordinates b n : E), (b.ofZLatticeBasis ℝ) i⟫_ℝ = (n i : ℝ) := by
  classical
  let d := dualAmbientBasis b
  let z := d.restrictScalars ℤ
  change (innerₗ E) ((dualCoordinates b n : integralDual L) : E) ((b.ofZLatticeBasis ℝ) i) = _
  rw [← BilinForm.dualBasis_repr_apply ambientInnerNondegenerate (b.ofZLatticeBasis ℝ)]
  change d.repr (z.equivFun.symm n : E) i = _
  rw [← d.restrictScalars_repr_apply ℤ]
  have at_i := congrFun (z.equivFun.apply_symm_apply n) i
  exact congrArg (fun m : ℤ => (m : ℝ)) at_i

/-- The genuine dual pairing is the coordinate dot product, without an
orthogonality assumption on the lattice basis. -/
theorem dual_pairing_coordinates (b : Basis ι ℤ L) (n : ι → ℤ) (x : ι → ℝ) :
    ⟪(dualCoordinates b n : E), (realCoordinates b).symm x⟫_ℝ =
      ∑ i, (n i : ℝ) * x i := by
  let base := b.ofZLatticeBasis ℝ
  have coefficients (i : ι) : base.repr ((realCoordinates b).symm x) i = x i :=
    congrFun ((realCoordinates b).apply_symm_apply x) i
  have reconstruction : (∑ i, (x i) • base i) = (realCoordinates b).symm x := calc
    _ = ∑ i, (base.repr ((realCoordinates b).symm x) i) • base i :=
      Finset.sum_congr rfl (fun i _ => by rw [coefficients])
    _ = _ := base.sum_repr _
  calc
    _ = ⟪(dualCoordinates b n : E), ∑ i, (x i) • base i⟫_ℝ := by rw [reconstruction]
    _ = _ := by
      simp only [inner_sum, real_inner_smul_right, base, dual_pairing_basis, mul_comm]

-- The frequency covector read by the product torus is exactly a dual vector.
theorem negative_phase_dual (b : Basis ι ℤ L) (n : ι → ℤ) (x : ι → ℝ) :
    phase (-n) x = Complex.exp
      ((↑(-2 * Real.pi * ⟪(realCoordinates b).symm x, (dualCoordinates b n : E)⟫_ℝ)) *
        Complex.I) := by
  rw [phase_eq_exp, real_inner_comm, dual_pairing_coordinates]
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- Pushing coordinate Lebesgue measure to the ambient space divides
its Lebesgue measure by the actual lattice covolume. -/
theorem map_inverseCoordinates_volume (b : Basis ι ℤ L) :
    Measure.map (realCoordinates b).symm volume =
      (ENNReal.ofReal (ZLattice.covolume L))⁻¹ • (volume : Measure E) := by
  ext s hs
  have preimage : (realCoordinates b).symm ⁻¹' s = (b.ofZLatticeBasis ℝ).equivFun '' s :=
    ((b.ofZLatticeBasis ℝ).equivFun.image_eq_preimage_symm s).symm
  rw [Measure.map_apply (realCoordinates b).symm.continuous.measurable hs, Measure.smul_apply,
    smul_eq_mul, preimage]
  rw [ZLattice.volume_image_eq_volume_div_covolume' L b hs.nullMeasurableSet,
    ENNReal.div_eq_inv_mul]

theorem integral_inverseCoordinates (b : Basis ι ℤ L) (f : E → ℂ) :
    (∫ x, f ((realCoordinates b).symm x)) = (ZLattice.covolume L)⁻¹ • (∫ y, f y) := by
  have mapped : (∫ x, f ((realCoordinates b).symm x)) =
      ∫ y, f y ∂Measure.map (realCoordinates b).symm volume :=
    ((realCoordinates b).symm.toHomeomorph.measurableEmbedding.integral_map f).symm
  rw [mapped, map_inverseCoordinates_volume, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (ZLattice.covolume_pos L volume).le]

/-- Ambient Gaussian with precision a (equal to π/s² for width s). -/
def gaussian (a : ℝ) (x : E) : ℂ :=
  (Real.exp (-a * ‖x‖ ^ 2) : ℂ)

/-- The Fourier amplitude is real and positive; the dual precision is π²/a. -/
theorem fourier_gaussian {a : ℝ} (aPos : 0 < a) (w : E) :
    𝓕 (gaussian a : E → ℂ) w =
      (((Real.pi / a) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        gaussian (Real.pi ^ 2 / a) w := by
  have asComplex : gaussian a = fun x : E => Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    funext x
    simp only [gaussian, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_pow]
  have aRe : 0 < (a : ℂ).re := by simpa using aPos
  rw [asComplex, fourier_gaussian_innerProductSpace aRe w]
  rw [Complex.ofReal_cpow (div_nonneg Real.pi_pos.le aPos.le)]
  simp only [gaussian, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]
  congr 2
  ring

/-- In a lattice basis the transform coefficient is the ambient Gaussian
transform at the genuine dual index, divided by the covolume. -/
theorem gaussian_coefficient (b : Basis ι ℤ L) (a : ℝ) (n : ι → ℤ) :
    (∫ x, phase (-n) x * gaussian a ((realCoordinates b).symm x)) =
      (ZLattice.covolume L)⁻¹ • 𝓕 (gaussian a : E → ℂ) (dualCoordinates b n : E) := by
  simp_rw [negative_phase_dual b]
  rw [Real.fourier_eq', ← integral_inverseCoordinates b]
  simp only [smul_eq_mul]

/-- Pull the ambient Gaussian back to the unit coordinate grid. -/
def gaussianInCoordinates (b : Basis ι ℤ L) (a : ℝ) : C(ι → ℝ, ℂ) :=
  ⟨fun x => gaussian a ((realCoordinates b).symm x), by unfold gaussian; fun_prop⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- On a compact set of shifts the Gaussian tails have a single summable
majorant: the lattice Gaussian at half the precision, times a fixed
constant. This proves local normal convergence on the genuine grid. -/
theorem gaussian_locally_summable (b : Basis ι ℤ L) {a : ℝ} (aPos : 0 < a)
    (K : Compacts (ι → ℝ)) :
    Summable fun n : ι → ℤ => ‖(translated (gaussianInCoordinates b a) n).restrict K‖ := by
  obtain ⟨R, RPos, bounded⟩ :=
    (K.isCompact.image (realCoordinates b).symm.continuous).isBounded.exists_pos_norm_le
  have gaussSum : Summable fun n : ι → ℤ =>
      Real.exp (-(a / 2) * ‖(b.equivFun.symm n : E)‖ ^ 2) := by
    simpa only [sub_zero, Function.comp_def] using
      (summable_shifted_gaussian L (half_pos aPos) (0 : E)).comp_injective b.equivFun.symm.injective
  refine (gaussSum.mul_left (Real.exp (a * R ^ 2))).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).mpr ?_
  intro x
  change ‖gaussian a ((realCoordinates b).symm ((x : ι → ℝ) + integerCast n))‖ ≤ _
  rw [map_add, inverseCoordinates_integerCast]
  simp only [gaussian, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  let z := (realCoordinates b).symm (x : ι → ℝ)
  let t : E := b.equivFun.symm n
  have normZ : ‖z‖ ≤ R := bounded z ⟨x, x.property, rfl⟩
  have normTriangle : ‖t‖ ≤ ‖z + t‖ + ‖z‖ := by
    simpa only [add_comm z t, add_sub_cancel_right] using norm_sub_le (z + t) z
  have square := (sq_le_sq₀ (norm_nonneg t) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    normTriangle
  have halfSquare : ‖t‖ ^ 2 / 2 ≤ ‖z + t‖ ^ 2 + ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg (‖z + t‖ - ‖z‖)]
  have normZSquare := (sq_le_sq₀ (norm_nonneg z) RPos.le).mpr normZ
  change -a * ‖z + t‖ ^ 2 ≤ a * R ^ 2 + -(a / 2) * ‖t‖ ^ 2
  nlinarith [mul_le_mul_of_nonneg_left halfSquare aPos.le,
    mul_le_mul_of_nonneg_left normZSquare aPos.le]

theorem integrable_gaussianCoordinates (b : Basis ι ℤ L) {a : ℝ} (aPos : 0 < a) :
    Integrable (gaussianInCoordinates b a) := by
  have ambient : Integrable (gaussian a : E → ℂ) := by
    change Integrable (fun x : E => (Real.exp (-a * ‖x‖ ^ 2) : ℂ))
    simp only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]
    simpa only [zero_mul, add_zero] using
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (a : ℂ))
        (by simpa using aPos) 0 (0 : E))
  have integralMap : Integrable (gaussian a : E → ℂ)
      (Measure.map (realCoordinates b).symm volume) := by
    rw [map_inverseCoordinates_volume]
    exact ambient.smul_measure (ENNReal.inv_ne_top.mpr (by
      simp [ENNReal.ofReal_eq_zero, not_le.mpr (ZLattice.covolume_pos L volume)]))
  exact (realCoordinates b).symm.toHomeomorph.measurableEmbedding.integrable_map_iff.mp integralMap

/-- The nonnegative Fourier coefficient amplitude at Gaussian precision a. -/
def amplitude (L : Submodule ℤ E) (a : ℝ) : ℝ :=
  (Real.pi / a) ^ ((Module.finrank ℝ E : ℝ) / 2) / ZLattice.covolume L

theorem gaussian_coefficient_explicit (b : Basis ι ℤ L) {a : ℝ} (aPos : 0 < a) (n : ι → ℤ) :
    (∫ x, phase (-n) x * gaussianInCoordinates b a x) =
      (amplitude L a : ℂ) * gaussian (Real.pi ^ 2 / a) (dualCoordinates b n : E) := by
  change (∫ x, phase (-n) x * gaussian a ((realCoordinates b).symm x)) = _
  have amplitudeComplex : (amplitude L a : ℂ) = (ZLattice.covolume L : ℂ)⁻¹ *
      (((Real.pi / a) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    rw [amplitude, Complex.ofReal_div, div_eq_mul_inv, mul_comm]
  rw [gaussian_coefficient, fourier_gaussian aPos, amplitudeComplex]
  simp only [Complex.real_smul, Complex.ofReal_inv, mul_assoc]

/-- Absolute convergence of the actual dual Gaussian Fourier coefficients. -/
theorem gaussian_dual_coefficients_summable (b : Basis ι ℤ L) {a : ℝ} (aPos : 0 < a) :
    Summable fun n : ι → ℤ =>
      (amplitude L a : ℂ) * gaussian (Real.pi ^ 2 / a) (dualCoordinates b n : E) := by
  let : DiscreteTopology (integralDual L) := by
    rw [← dualAmbientBasis_span b]
    infer_instance
  have dualPos : 0 < Real.pi ^ 2 / a := div_pos (pow_pos Real.pi_pos 2) aPos
  have summableReal : Summable fun n : ι → ℤ =>
      Real.exp (-(Real.pi ^ 2 / a) * ‖(dualCoordinates b n : E)‖ ^ 2) := by
    simpa only [Function.comp_def, sub_zero] using
      (summable_shifted_gaussian (integralDual L) dualPos 0).comp_injective
        (dualCoordinates b).injective
  exact (Complex.summable_ofReal.mpr summableReal).mul_left (amplitude L a : ℂ)

/-- The shifted Gaussian lattice mass has its actual Fourier expansion,
including the exact covolume and dual Gaussian weights. -/
theorem shiftedGaussian_poisson_expansion (b : Basis ι ℤ L) {a : ℝ} (aPos : 0 < a) (y : E) :
    (shiftedGaussianMass L a y : ℂ) = ∑' n : ι → ℤ,
      ((amplitude L a : ℂ) * gaussian (Real.pi ^ 2 / a) (dualCoordinates b n : E)) *
        phase n ((realCoordinates b) (-y)) := by
  let f := gaussianInCoordinates b a
  have coeffs := gaussian_coefficient_explicit b aPos
  have summableCoeffs : Summable fun n : ι → ℤ => ∫ x, phase (-n) x * f x :=
    (gaussian_dual_coefficients_summable b aPos).congr fun n => (coeffs n).symm
  have reindex : periodization f (realCoordinates b (-y)) =
      (shiftedGaussianMass L a y : ℂ) := by
    calc
      _ = ∑' n : ι → ℤ, gaussian a ((b.equivFun.symm n : E) - y) := by
        refine tsum_congr fun n => ?_
        change gaussian a ((realCoordinates b).symm (realCoordinates b (-y) + integerCast n)) = _
        rw [map_add, ContinuousLinearEquiv.symm_apply_apply, inverseCoordinates_integerCast,
          sub_eq_add_neg, add_comm]
      _ = ∑' z : L, gaussian a ((z : E) - y) :=
        b.equivFun.symm.toEquiv.tsum_eq (fun z : L => gaussian a ((z : E) - y))
      _ = _ := by simp only [gaussian, shiftedGaussianMass, Complex.ofReal_tsum]
  rw [← reindex, coordinate_poisson f (integrable_gaussianCoordinates b aPos)
    (gaussian_locally_summable b aPos) summableCoeffs]
  exact tsum_congr fun n => congrArg
    (fun z : ℂ => z * phase n (realCoordinates b (-y))) (coeffs n)

theorem phase_zero (n : ι → ℤ) : phase n 0 = 1 := by
  simp [phase_eq_exp]

/-- At the origin, the Fourier expansion is the dual Gaussian sum times
the amplitude, with no phase factors left. -/
theorem gaussian_poisson_precision (b : Basis ι ℤ L) {a : ℝ} (aPos : 0 < a) :
    shiftedGaussianMass L a 0 =
      amplitude L a * shiftedGaussianMass (integralDual L) (Real.pi ^ 2 / a) 0 := by
  apply Complex.ofReal_injective
  calc
    _ = ∑' n : ι → ℤ, (amplitude L a : ℂ) *
        gaussian (Real.pi ^ 2 / a) (dualCoordinates b n : E) := by
      simpa only [neg_zero, map_zero, phase_zero, mul_one] using
        shiftedGaussian_poisson_expansion b aPos 0
    _ = ∑' w : integralDual L, (amplitude L a : ℂ) * gaussian (Real.pi ^ 2 / a) (w : E) :=
      (dualCoordinates b).toEquiv.tsum_eq
        (fun w : integralDual L => (amplitude L a : ℂ) * gaussian (Real.pi ^ 2 / a) (w : E))
    _ = _ := by
      simp only [shiftedGaussianMass, sub_zero, Complex.ofReal_mul, Complex.ofReal_tsum,
        gaussian, tsum_mul_left]

/-- The actual translated Gaussian mass is maximized at zero: each dual
coefficient is nonnegative, and translation only changes its phase. -/
theorem shiftedGaussian_le_unshifted (b : Basis ι ℤ L) {a : ℝ} (aPos : 0 < a) (y : E) :
    shiftedGaussianMass L a y ≤ shiftedGaussianMass L a 0 := by
  let coefficient (n : ι → ℤ) := (amplitude L a : ℂ) *
    gaussian (Real.pi ^ 2 / a) (dualCoordinates b n : E)
  let r (n : ι → ℤ) := amplitude L a *
    Real.exp (-(Real.pi ^ 2 / a) * ‖(dualCoordinates b n : E)‖ ^ 2)
  let ph (n : ι → ℤ) := phase n (realCoordinates b (-y))
  have amplitudeNonneg : 0 ≤ amplitude L a :=
    div_nonneg (Real.rpow_nonneg (div_nonneg Real.pi_pos.le aPos.le) _)
      (ZLattice.covolume_pos L volume).le
  have rNonnegative (n : ι → ℤ) : 0 ≤ r n := mul_nonneg amplitudeNonneg (Real.exp_nonneg _)
  have ofRealEq (n : ι → ℤ) : coefficient n = (r n : ℂ) := by
    simp only [coefficient, r, gaussian, Complex.ofReal_mul]
  have normEq (n : ι → ℤ) : ‖coefficient n * ph n‖ = r n := by
    rw [norm_mul, show ‖ph n‖ = 1 from norm_phase _ _, mul_one, ofRealEq,
      Complex.norm_real, Real.norm_of_nonneg (rNonnegative n)]
  have normSummable : Summable fun n => ‖coefficient n * ph n‖ := by
    apply (gaussian_dual_coefficients_summable b aPos).norm.congr
    intro n
    change ‖coefficient n‖ = ‖coefficient n * ph n‖
    rw [norm_mul (coefficient n) (ph n), show ‖ph n‖ = 1 from norm_phase _ _, mul_one]
  have reindex : (∑' n : ι → ℤ, r n) = shiftedGaussianMass L a 0 := calc
    _ = ∑' w : integralDual L, amplitude L a *
        Real.exp (-(Real.pi ^ 2 / a) * ‖(w : E)‖ ^ 2) :=
      (dualCoordinates b).toEquiv.tsum_eq (fun w : integralDual L => amplitude L a *
        Real.exp (-(Real.pi ^ 2 / a) * ‖(w : E)‖ ^ 2))
    _ = _ := by
      rw [tsum_mul_left, gaussian_poisson_precision b aPos]
      simp only [shiftedGaussianMass, sub_zero]
  have massNonnegative : 0 ≤ shiftedGaussianMass L a y :=
    tsum_nonneg fun _ => Real.exp_nonneg _
  calc
    _ = ‖(shiftedGaussianMass L a y : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg massNonnegative]
    _ = ‖∑' n, coefficient n * ph n‖ :=
      congrArg norm (shiftedGaussian_poisson_expansion b aPos y)
    _ ≤ ∑' n, ‖coefficient n * ph n‖ := norm_tsum_le_tsum_norm normSummable
    _ = _ := (tsum_congr normEq).trans reindex

/-- Gaussian mass with the same width convention as R189. -/
def theta (L : Submodule ℤ E) (s : ℝ) (y : E) : ℝ :=
  shiftedGaussianMass L (Real.pi / s ^ 2) y

omit [Fintype ι] in
/-- R189, equation (1), with the actual lattice covolume and integral dual. -/
theorem gaussian_poisson_eq_one (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (sPos : 0 < s) :
    theta L s 0 = s ^ Module.finrank ℝ E / ZLattice.covolume L * theta (integralDual L) s⁻¹ 0 := by
  let b := Free.chooseBasis ℤ L
  let : Finite (Free.ChooseBasisIndex ℤ L) := Module.Finite.finite_basis b
  let : Fintype (Free.ChooseBasisIndex ℤ L) := Fintype.ofFinite _
  have precisionPos : 0 < Real.pi / s ^ 2 := div_pos Real.pi_pos (pow_pos sPos 2)
  have amp : amplitude L (Real.pi / s ^ 2) = s ^ Module.finrank ℝ E / ZLattice.covolume L := by
    have quotient : Real.pi / (Real.pi / s ^ 2) = s ^ 2 := by
      field_simp [Real.pi_ne_zero, sPos.ne']
    rw [amplitude, quotient]
    congr 1
    rw [← Real.rpow_two, ← Real.rpow_mul sPos.le,
      show (2 : ℝ) * ((Module.finrank ℝ E : ℝ) / 2) = (Module.finrank ℝ E : ℝ) by ring,
      Real.rpow_natCast]
  have reciprocal : Real.pi ^ 2 / (Real.pi / s ^ 2) = Real.pi / (s⁻¹) ^ 2 := by
    field_simp [Real.pi_ne_zero, sPos.ne']
  rw [theta, gaussian_poisson_precision b precisionPos, amp, reciprocal, theta]

omit [Fintype ι] in
/-- The translated Gaussian mass estimate preceding equation (1). -/
theorem theta_le_at_origin (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (sPos : 0 < s) (y : E) : theta L s y ≤ theta L s 0 := by
  let b := Free.chooseBasis ℤ L
  let : Finite (Free.ChooseBasisIndex ℤ L) := Module.Finite.finite_basis b
  let : Fintype (Free.ChooseBasisIndex ℤ L) := Fintype.ofFinite _
  exact shiftedGaussian_le_unshifted b (div_pos Real.pi_pos (pow_pos sPos 2)) y

end
end KiwiLean.R189.LatticeGaussianPoisson
