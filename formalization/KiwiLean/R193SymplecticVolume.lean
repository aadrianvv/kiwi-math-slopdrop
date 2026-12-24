import KiwiLean.R193ProductEndpoint
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Coordinate and Jacobian bridge for R193's reverse-volume input

A single standard symplectic unit-ball embedding into the product of
the interiors of a body and its polar suffices. Its volume is exactly
the required `π^n/n!`, so neither maximal capacity nor a family of
embeddings with capacity tending to 4 is used here. The endpoint still
takes the embedding as an input. This is the volume implication of
the customary polar-product symplectic approach to Mahler.
-/

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KiwiLean.R193SymplecticVolume

open R193UpperCollision (Space closedPolar evaluation)
open R193PolarSample (isClosed_closedPolar)
open R193ProductEndpoint (ReverseVolumeProductBound)

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Phase (n : ℕ) := Eucl n × Eucl n

variable {n : ℕ}

/-- The linear identification of the Euclidean implementation with
Kiwi's ordinary finite real coordinate space. -/
noncomputable def coordinates (n : ℕ) : Eucl n ≃L[ℝ] Space n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

noncomputable def euclideanBody (K : Set (Space n)) : Set (Eucl n) :=
  coordinates n ⁻¹' K

noncomputable def euclideanPolar (C : Set (Eucl n)) : Set (Eucl n) :=
  {p | ∀ x ∈ C, ⟪x, p⟫_ℝ ≤ 1}

theorem inner_eq_coordinate_pairing (x p : Eucl n) :
    ⟪x, p⟫_ℝ = evaluation (coordinates n x) (coordinates n p) := by
  rw [PiLp.inner_apply]
  change (∑ i, ⟪x i, p i⟫_ℝ) = ∑ i, p i * x i
  simp [mul_comm]

/-- Exact polar transport, not merely an equivalence up to a dilation. -/
theorem euclideanPolar_euclideanBody (K : Set (Space n)) :
    euclideanPolar (euclideanBody K) = euclideanBody (closedPolar K) := by
  ext p
  constructor
  · intro h x hx
    have hz := h ((coordinates n).symm x) (by simpa [euclideanBody] using hx)
    simpa only [inner_eq_coordinate_pairing, ContinuousLinearEquiv.apply_symm_apply] using hz
  · intro h x hx
    rw [inner_eq_coordinate_pairing]
    exact h (coordinates n x) hx

theorem volume_euclideanBody (K : Set (Space n)) (hK : MeasurableSet K) :
    volume (euclideanBody K) = volume K :=
  (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hK.nullMeasurableSet

theorem volume_euclideanPolar_body (K : Set (Space n)) :
    volume (euclideanPolar (euclideanBody K)) = volume (closedPolar K) := by
  rw [euclideanPolar_euclideanBody, volume_euclideanBody _ (isClosed_closedPolar K).measurableSet]

theorem euclideanBody_compact (K : Set (Space n)) (hK : IsCompact K) :
    IsCompact (euclideanBody K) :=
  (coordinates n).toHomeomorph.isCompact_preimage.mpr hK

theorem euclideanBody_convex (K : Set (Space n)) (hK : Convex ℝ K) :
    Convex ℝ (euclideanBody K) := hK.linear_preimage (coordinates n).toLinearMap

theorem euclideanBody_origin (K : Set (Space n)) (hK : (0 : Space n) ∈ interior K) :
    (0 : Eucl n) ∈ interior (euclideanBody K) := by
  have pre : coordinates n ⁻¹' interior K = interior (coordinates n ⁻¹' K) :=
    (coordinates n).toHomeomorph.preimage_interior K
  rw [euclideanBody, ← pre]
  change coordinates n (0 : Eucl n) ∈ interior K
  simpa only [map_zero] using hK

theorem euclideanBody_symmetric (K : Set (Space n)) (hK : ∀ x ∈ K, -x ∈ K) :
    ∀ x, x ∈ euclideanBody K ↔ -x ∈ euclideanBody K := by
  intro x
  change coordinates n x ∈ K ↔ coordinates n (-x) ∈ K
  rw [map_neg]
  exact ⟨hK _, fun h => by simpa only [neg_neg] using hK _ h⟩

/-- Drop the `π` from the ball capacity: capacity π is exactly the
usual open Euclidean unit ball in phase space. -/
def unitPhaseBall (n : ℕ) : Set (Phase n) :=
  {z | ‖z.1‖^2 + ‖z.2‖^2 < 1}

/-- The standard capacity-defined ball at capacity π is the exact
open unit ball used here. -/
theorem capacityPi_eq_unitPhaseBall (n : ℕ) :
    {z : Phase n | Real.pi * (‖z.1‖^2 + ‖z.2‖^2) < Real.pi} = unitPhaseBall n := by
  ext z
  change Real.pi * (‖z.1‖^2 + ‖z.2‖^2) < Real.pi ↔ ‖z.1‖^2 + ‖z.2‖^2 < 1
  exact mul_lt_iff_lt_one_right Real.pi_pos

noncomputable def standardForm (v w : Phase n) : ℝ :=
  ⟪v.1, w.2⟫_ℝ - ⟪w.1, v.2⟫_ℝ

def PreservesForm (A : Phase n →L[ℝ] Phase n) : Prop :=
  ∀ v w, standardForm (A v) (A w) = standardForm v w

def interiorPolarProduct (C : Set (Eucl n)) : Set (Phase n) :=
  interior C ×ˢ interior (euclideanPolar C)

/-- Direct geometric supplier needed at capacity π; no comparison to
the optimal capacity is assumed. -/
structure UnitSymplecticWitness (C : Set (Eucl n)) where
  map : Phase n → Phase n
  differentiable : DifferentiableOn ℝ map (unitPhaseBall n)
  injective : InjOn map (unitPhaseBall n)
  adequate : MapsTo map (unitPhaseBall n) (interiorPolarProduct C)
  preserves : ∀ z ∈ unitPhaseBall n, PreservesForm (fderiv ℝ map z)

private noncomputable def formBilin (n : ℕ) : LinearMap.BilinForm ℝ (Phase n) :=
  LinearMap.mk₂ ℝ standardForm
    (by intro a b w; simp [standardForm, inner_add_left, inner_add_right]; ring)
    (by intro c a w; simp [standardForm, real_inner_smul_left, real_inner_smul_right]; ring)
    (by intro w a b; simp [standardForm, inner_add_left, inner_add_right]; ring)
    (by intro c w a; simp [standardForm, real_inner_smul_left, real_inner_smul_right]; ring)

private theorem formBilin_nondegenerate (n : ℕ) : (formBilin n).Nondegenerate := by
  constructor <;> intro v hv <;> apply Prod.ext
  · have z : standardForm v (0, v.1) = 0 := hv (0, v.1)
    simpa [standardForm] using z
  · have z : standardForm v (v.2, 0) = 0 := hv (v.2, 0)
    simpa [standardForm] using z
  · have z : standardForm (0, v.1) v = 0 := hv (0, v.1)
    simpa [standardForm] using z
  · have z : standardForm (v.2, 0) v = 0 := hv (v.2, 0)
    simpa [standardForm] using z

/-- The determinant is unit magnitude because the nondegenerate
alternating form is invariant by congruence. -/
theorem abs_det_of_preservesForm (A : Phase n →L[ℝ] Phase n) (hA : PreservesForm A) :
    |A.det| = 1 := by
  classical
  let b := Module.Free.chooseBasis ℝ (Phase n)
  let B := formBilin n
  have congruent : B.comp A.toLinearMap A.toLinearMap = B := by
    apply LinearMap.ext₂
    exact hA
  have matrices := LinearMap.BilinForm.toMatrix_comp b b B A.toLinearMap A.toLinearMap
  rw [congruent] at matrices
  have determinant := congrArg Matrix.det matrices
  simp only [Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at determinant
  have nz : (LinearMap.BilinForm.toMatrix b B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp (formBilin_nondegenerate n)
  have sq : (LinearMap.det A.toLinearMap)^2 = 1 := by
    apply mul_left_cancel₀ nz
    calc
      _ = LinearMap.det A.toLinearMap * (LinearMap.BilinForm.toMatrix b B).det *
          LinearMap.det A.toLinearMap := by ring
      _ = _ := by rw [← determinant, mul_one]
  change |LinearMap.det A.toLinearMap| = 1
  nlinarith [sq_abs (LinearMap.det A.toLinearMap), abs_nonneg (LinearMap.det A.toLinearMap)]

theorem volume_preserving_on_open_phase_set {U : Set (Phase n)} (hU : IsOpen U)
    {f : Phase n → Phase n} (diff : DifferentiableOn ℝ f U) (inj : InjOn f U)
    (symp : ∀ x ∈ U, PreservesForm (fderiv ℝ f x)) :
    volume (f '' U) = volume U := by
  let : (volume : Measure (Phase n)).IsAddHaarMeasure := by
    change ((volume : Measure (Eucl n)).prod volume).IsAddHaarMeasure
    infer_instance
  have derivatives (x) (hx : x ∈ U) : HasFDerivWithinAt f (fderiv ℝ f x) U x :=
    ((diff x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt
  have jac := lintegral_abs_det_fderiv_eq_addHaar_image volume hU.measurableSet derivatives inj
  rw [← jac]
  calc
    _ = ∫⁻ x in U, (1 : ℝ≥0∞) ∂volume :=
      setLIntegral_congr_fun hU.measurableSet fun x hx => by
        rw [abs_det_of_preservesForm (fderiv ℝ f x) (symp x hx), ENNReal.ofReal_one]
    _ = _ := setLIntegral_one _

theorem isOpen_unitPhaseBall (n : ℕ) : IsOpen (unitPhaseBall n) :=
  isOpen_lt (by fun_prop) continuous_const

theorem volume_unitPhaseBall [NeZero n] :
    volume (unitPhaseBall n) = ENNReal.ofReal (Real.pi^n/(n.factorial : ℝ)) := by
  let E := WithLp 2 (Phase n)
  have dimension : Module.finrank ℝ E = 2*n := by
    rw [(WithLp.linearEquiv 2 ℝ (Phase n)).finrank_eq, Module.finrank_prod]
    simp [Eucl, two_mul]
  have ball : unitPhaseBall n = WithLp.toLp 2 ⁻¹' Metric.ball (0 : E) 1 := by
    ext z
    simp only [unitPhaseBall, mem_ofPred_eq, mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [← show ‖(WithLp.toLp 2 z : E)‖^2 = ‖z.1‖^2 + ‖z.2‖^2 from WithLp.prod_norm_sq_eq_of_L2 _]
    constructor <;> intro h <;> nlinarith [norm_nonneg (WithLp.toLp 2 z : E)]
  rw [ball, (WithLp.volume_preserving_toLp (Eucl n) (Eucl n)).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    InnerProductSpace.volume_ball_of_dim_even dimension]
  simp

/-- Actual manuscript premise from one embedding of the unit phase
ball, on the exact original coordinate volume and polar. -/
theorem reverseVolume_of_unitSymplectic (K : Set (Space n)) (hn : 1 ≤ n)
    (hK : MeasurableSet K) (e : UnitSymplecticWitness (euclideanBody K)) :
    ReverseVolumeProductBound K := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  unfold ReverseVolumeProductBound
  rw [← volume_unitPhaseBall,
    ← volume_preserving_on_open_phase_set (isOpen_unitPhaseBall n) e.differentiable e.injective e.preserves]
  have comp := measure_mono (μ := (volume : Measure (Phase n))) e.adequate.image_subset
  refine comp.trans ?_
  rw [interiorPolarProduct, Measure.volume_eq_prod, Measure.prod_prod]
  rw [← volume_euclideanBody K hK, ← volume_euclideanPolar_body K]
  exact mul_le_mul' (measure_mono interior_subset) (measure_mono interior_subset)

/-- A direct bridge for an extended-real stronger volume theorem in the
Euclidean implementation, e.g. the original LTS statement. -/
theorem reverseVolume_of_euclideanStrong (K : Set (Space n)) (hK : MeasurableSet K)
    (strong : (4 : ℝ≥0∞)^n / (n.factorial : ℝ≥0∞) ≤
      volume (euclideanBody K) * volume (euclideanPolar (euclideanBody K))) :
    ReverseVolumeProductBound K := by
  unfold ReverseVolumeProductBound
  rw [volume_euclideanBody K hK, volume_euclideanPolar_body K] at strong
  refine le_trans ?_ strong
  have fac : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have lepow : Real.pi ^ n ≤ (4 : ℝ)^n := pow_le_pow_left₀ Real.pi_nonneg Real.pi_lt_four.le _
  have hh := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right lepow fac.le)
  have e : ENNReal.ofReal ((4 : ℝ)^n / (n.factorial : ℝ)) =
      (4 : ℝ≥0∞)^n/(n.factorial : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos fac, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_natCast]
    norm_num
  exact hh.trans_eq e

end KiwiLean.R193SymplecticVolume
