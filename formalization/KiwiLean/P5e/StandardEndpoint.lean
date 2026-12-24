import KiwiLean.P5e.PlanarRotation
import KiwiLean.P5d.CanonicalBrownian

/-! Identify the unit endpoint law of the canonical identity-covariance
Wiener measure by the two coordinate coefficients of an arbitrary dual
test. No additional path-law hypothesis is needed. -/
namespace KiwiLean.P5e.Pieces
open MeasureTheory ProbabilityTheory KiwiLean.P5d Matrix
noncomputable section

abbrev unitCov := (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem scalar_char (L : StrongDual ℝ ℝ) :
    charFunDual (normal 1) L = charFun (normal 1) (L 1) := by
  rw [charFunDual_apply,charFun_apply_real]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have he : L x = L 1 * x := by rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  simp only [he,Complex.ofReal_mul]

theorem axes_variance (L : StrongDual ℝ Plane) :
    ProbabilityTheory.variance (fun ω : GaussianStream 2 ↦ (L.comp axes) (streamSteps ω 0))
        (streamLaw unitCov : Measure (GaussianStream 2)) =
      (L (1,0))^2 + (L (0,1))^2 := by
  rw [(stream_iid _).variance_matrix,stream_covariance (show unitCov.PosSemidef from
    Matrix.PosSemidef.one),one_mulVec,dotProduct,Fin.sum_univ_two]
  have h₀ : weights (L.comp axes) 0 = L (1,0) := by
    change L (axes (Pi.single (0 : Fin 2) (1:ℝ))) = _
    congr 1
  have h₁ : weights (L.comp axes) 1 = L (0,1) := by
    change L (axes (Pi.single (1 : Fin 2) (1:ℝ))) = _
    congr 1
  simp only [Pi.star_apply,star_trivial,h₀,h₁,sq]

theorem standard_endpoint :
    (wiener unitCov : Measure (WalkPath 2)).map (endpoint axes) = planar 1 := by
  let B := (wiener unitCov : Measure (WalkPath 2))
  have hw : (fun w : WalkPath 2 ↦ w 1) =ᵐ[B] normalizedIncrement 0 0 := by
    filter_upwards [(wiener_spec unitCov).start] with w hw
    have he : meshNode 0 (0 : Fin (0+1)).succ = 1 := by
      apply Subtype.ext
      norm_num [meshNode]
    have hz : meshNode 0 (0 : Fin (0+1)).castSucc = 0 := by
      apply Subtype.ext
      norm_num [meshNode]
    simp only [normalizedIncrement,meshSample,he,hz,hw]
    simp
  apply Measure.ext_of_charFunDual
  funext L
  have ht : (B.map (endpoint axes)).map L =
      gaussianReal 0 ((L (1,0))^2 + (L (0,1))^2).toNNReal := by
    rw [Measure.map_map L.continuous.measurable (endpoint_meas axes)]
    have he : L ∘ endpoint axes =ᵐ[B] fun w ↦ L (axes (normalizedIncrement 0 0 w)) :=
      hw.mono fun w h ↦ congrArg (fun x ↦ L (axes x)) h
    rw [Measure.map_congr he,← axes_variance]
    exact ((wiener_spec unitCov).gaussian 0 0 (L.comp axes)).map_eq
  rw [charFunDual_eq_charFun_map_one,ht,planar,charFunDual_prod,scalar_char,scalar_char]
  change charFun (gaussianReal 0 ((L (1,0))^2 + (L (0,1))^2).toNNReal) 1 =
    charFun (normal 1) (L (1,0)) * charFun (normal 1) (L (0,1))
  simp only [normal,charFun_gaussianReal,← Complex.exp_add,
    Real.coe_toNNReal _ (by positivity : 0 ≤ (L (1,0))^2 + (L (0,1))^2)]
  congr 1
  simp
  ring

#print axioms standard_endpoint
end
end KiwiLean.P5e.Pieces