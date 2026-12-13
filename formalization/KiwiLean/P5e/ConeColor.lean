import KiwiLean.P5e.RestartDStandard

/-! The canonical square root acts simultaneously on the Gaussian
stream, its polygonal approximations, and the continuous path law. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory ProbabilityTheory Filter KiwiLean.P5d KiwiLean.P5e.RestartD
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)

def color (S : Matrix (Fin d) (Fin d) ℝ) : Euclid d →L[ℝ] Euclid d :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)

def colorVec (S : Matrix (Fin d) (Fin d) ℝ) : VectorD d →L[ℝ] VectorD d :=
  (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp
    ((color S).comp (toEuclidean d))

def colorPath (S : Matrix (Fin d) (Fin d) ℝ) (w : WalkPath d) : WalkPath d :=
  (⟨colorVec S,(colorVec S).continuous⟩ : C(VectorD d,VectorD d)).comp w

theorem color_cont (S : Matrix (Fin d) (Fin d) ℝ) : Continuous (colorPath S) :=
  ContinuousMap.continuous_postcomp (⟨colorVec S,(colorVec S).continuous⟩ : C(VectorD d,VectorD d))

theorem color_step (S : Matrix (Fin d) (Fin d) ℝ) :
    (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map (color S) =
      multivariateGaussian 0 S := by
  rw [multivariateGaussian_zero_one,multivariateGaussian]
  simp only [zero_add,color]

theorem color_stream (S : Matrix (Fin d) (Fin d) ℝ) :
    (streamLaw (1 : Matrix (Fin d) (Fin d) ℝ) : Measure (GaussianStream d)).map (fun x i ↦ color S (x i)) =
      (streamLaw S : Measure (GaussianStream d)) := by
  change (Measure.infinitePi (fun _ : ℕ ↦ multivariateGaussian 0
    (1 : Matrix (Fin d) (Fin d) ℝ))).map (fun x i ↦ color S (x i)) =
      Measure.infinitePi (fun _ : ℕ ↦ multivariateGaussian 0 S)
  rw [Measure.infinitePi_map_pi _ (f := fun _ ↦ color S) (fun _ ↦ (color S).continuous.measurable)]
  simp only [color_step]

private theorem commute (S : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    colorPath S ∘ (polygonal n ∘ streamSteps) = (polygonal n ∘ streamSteps) ∘
      (fun x : GaussianStream d ↦ fun i ↦ color S (x i)) := by
  funext x
  ext t : 1
  change colorVec S ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, ramp n i t • streamSteps x i) =
    (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, ramp n i t • streamSteps (fun j ↦ color S (x j)) i
  rw [map_smul,map_sum]
  simp only [map_smul]
  rfl

theorem color_wiener (S : Matrix (Fin d) (Fin d) ℝ) :
    (standard d : Measure (WalkPath d)).map (colorPath S) = wiener S := by
  let I := (1 : Matrix (Fin d) (Fin d) ℝ)
  let Y := fun x : GaussianStream d ↦ fun i ↦ color S (x i)
  have hy : Measurable Y := measurable_pi_iff.mpr (fun i ↦ (color S).continuous.measurable.comp
    (measurable_pi_apply i))
  have hs : (streamLaw I : Measure (GaussianStream d)).map Y = streamLaw S := color_stream S
  have hm := (color_cont S).measurable
  have he (j : ℕ) : (dyadicLaw (streamLaw I) streamSteps j).map (colorPath S) =
      dyadicLaw (streamLaw S) streamSteps j := by
    apply Subtype.ext
    have hg := (polygonal_measurable (2^j)).comp (stream_iid I).measurable
    change ((streamLaw I : Measure (GaussianStream d)).map (polygonal (2^j) ∘ streamSteps)).map
      (colorPath S) = (streamLaw S : Measure (GaussianStream d)).map (polygonal (2^j) ∘ streamSteps)
    rw [Measure.map_map hm hg,commute,← Measure.map_map hg hy,hs]
  have hl := (stream_iid I).dyadic_invariance (wiener_spec I)
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl (color_cont S)
  simp_rw [he] at hh
  exact congrArg (fun μ : ProbabilityMeasure (WalkPath d) ↦ (μ : Measure (WalkPath d)))
    (tendsto_nhds_unique hh ((stream_iid S).dyadic_invariance (wiener_spec S)))

#print axioms color_wiener
end
end KiwiLean.P5e.KOrder