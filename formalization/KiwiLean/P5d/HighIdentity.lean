import KiwiLean.P5d.HighRegular
import KiwiLean.P5d.HighOrthant
import KiwiLean.P5d.GaussianSums
import KiwiLean.P5d.FiniteGaussian

/-! The Gaussian stream with identity covariance realizes the product
orthant probabilities. These identities are used only for the reference
stream, never as independence assumptions on the original walk. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Matrix Finset Real
noncomputable section

variable {d n : ℕ}

abbrev identityMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := 1
abbrev reference (d : ℕ) : ProbabilityMeasure (GaussianStream d) := streamLaw (identityMatrix d)
abbrev law (d : ℕ) : Measure (GaussianStream d) := reference d

theorem standard_eq (d : ℕ) :
    (stepLaw (identityMatrix d) : Measure (VectorD d)) = standard d := by
  change (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map
    (EuclideanSpace.equiv (Fin d) ℝ) = _
  rw [multivariateGaussian_zero_one,← map_pi_eq_stdGaussian,Measure.map_map
    (by fun_prop) (by fun_prop)]
  exact Measure.map_id

theorem standard_centered (d : ℕ) : CenteredLaw (standard d) := by
  rw [← standard_eq]
  exact fun L ↦ ⟨_,(step_matching (identityMatrix d) L).map_eq⟩

theorem reference_partial (d n : ℕ) :
    (law d).map (fun ω ↦ walk (streamSteps ω) n) =
      (standard d).map (expand n d) := by
  exact ((stream_iid (identityMatrix d)).word n).gaussian_partial le_rfl
    (fun i _ ↦ (step_law (identityMatrix d) i).map_eq.trans (standard_eq d)) (standard_centered d)

theorem reference_trace (d : ℕ) : traceVariance streamSteps (law d) = d := by
  have he (c : Fin d) : variance (fun ω ↦ streamSteps ω 0 c) (law d) = 1 := by
    have hc := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M c c)
      (stream_covariance (S := identityMatrix d) PosSemidef.one)
    change covariance (fun ω ↦ streamSteps ω 0 c) (fun ω ↦ streamSteps ω 0 c) (law d)
      = (1 : Matrix (Fin d) (Fin d) ℝ) c c at hc
    have hm : AEMeasurable (fun ω ↦ streamSteps ω 0 c) (law d) :=
      ((measurable_pi_apply c).comp ((measurable_pi_apply 0).comp
        (stream_iid (identityMatrix d)).measurable)).aemeasurable
    rw [covariance_self hm,Matrix.one_apply_eq] at hc
    exact hc
  rw [traceVariance]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem reference_orthant (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R)
    (ht : 4*(d:ℝ)*R ≤ √n) :
    1/2 ≤ (2:ℝ)^d * (law d).real (streamSteps ⁻¹' jump n R) := by
  let r := R/√n
  have hr : 0 ≤ r := by unfold r; positivity
  have hd : 4*(d:ℝ)*r ≤ 1 := by
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact ht
  let S : Set (VectorD d) := {y | ∀ c, R < y c}
  have hm : MeasurableSet S := by
    simp only [S,Set.ofPred_forall]
    exact MeasurableSet.iInter
      (fun c ↦ measurableSet_lt measurable_const (measurable_pi_apply c))
  have he : expand n d ⁻¹' S = {x | ∀ c, r < x c} := by
    ext x
    apply forall_congr'
    intro c
    change R < √n*x c ↔ R/√n < x c
    rw [div_lt_iff₀ (by positivity),mul_comm]
  change 1/2 ≤ 2^d * (law d).real ((fun ω ↦ walk (streamSteps ω) n) ⁻¹' S)
  have hw : Measurable (fun ω : GaussianStream d ↦ walk (streamSteps ω) n) :=
    (vector_walk_measurable n).comp (stream_iid (identityMatrix d)).measurable
  rw [← map_measureReal_apply hw hm,reference_partial,
    map_measureReal_apply (expand n d).continuous.measurable hm,he]
  exact standard_lower hr hd

def attempts (d : ℕ) : ℕ := 2^(d+5)
def gapFactor (d : ℕ) := (128*d^2)^2

theorem jump_supply (hd : 1 ≤ d) (hn : 0 < n) :
    16 ≤ (attempts d:ℝ) * (law d).real
      (streamSteps ⁻¹' jump (gapFactor d*n) (3*radius d n)) := by
  have hp : 0 < gapFactor d*n := by unfold gapFactor; positivity
  have hb : 4*(d:ℝ)*(3*radius d n) ≤ √(gapFactor d*n:ℕ) := by
    unfold gapFactor radius
    push_cast
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
    linarith only [mul_nonneg (sq_nonneg (d:ℝ)) (Real.sqrt_nonneg n)]
  have he := reference_orthant hp (by unfold radius; positivity) hb
  unfold attempts
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_add]
  linarith only [he]

def radix (d : ℕ) := ratio (attempts d) (gapFactor d)

theorem reference_binary_mean (hd : 1 ≤ d) (j : ℕ) :
    (2:ℝ)^j / 2 ≤ expectedStrict (reference d) streamSteps (radix d ^ j) := by
  exact binary_mean (stream_iid (identityMatrix d)) (D := gapFactor d)
    (q := attempts d) (by unfold attempts; positivity)
    (fun n hn ↦ ⟨radius d n,regular_identity (stream_iid (identityMatrix d))
      (reference_trace d) hd hn,jump_supply hd hn⟩) j

#print axioms reference_binary_mean
end
end KiwiLean.P5d.High
