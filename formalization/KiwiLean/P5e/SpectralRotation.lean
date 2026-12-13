import KiwiLean.P5e.RestartDStandard

/-! Rotational invariance of all the continuous standard paths. It is
enough to rotate the input to the already checked polygonal limit,
and then the independent tape of unit windows. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory ProbabilityTheory Filter KiwiLean.P5d RestartD
open scoped ENNReal NNReal Topology
noncomputable section

variable {d : ℕ}

abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Rot (d : ℕ) := Euclid d ≃ₗᵢ[ℝ] Euclid d

def lift (T : Rot d) : VectorD d →L[ℝ] VectorD d :=
  (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp
    (T.toContinuousLinearEquiv.toContinuousLinearMap.comp (toEuclidean d))

theorem lift_apply (T : Rot d) (x : VectorD d) :
    toEuclidean d (lift T x) = T (toEuclidean d x) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply _

def post (T : Rot d) {X : Type*} [TopologicalSpace X] (x : C(X,VectorD d)) : C(X,VectorD d) :=
  (⟨lift T,(lift T).continuous⟩ : C(VectorD d,VectorD d)).comp x

theorem post_cont (T : Rot d) (X : Type*) [TopologicalSpace X] :
    Continuous (post T (X := X)) :=
  ContinuousMap.continuous_postcomp (⟨lift T,(lift T).continuous⟩ : C(VectorD d,VectorD d))

private theorem iid_post {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} (hf : Measurable f) (h : μ.map f = μ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun x i ↦ f (x i)) =
      Measure.infinitePi (fun _ : ℕ ↦ μ) := by
  rw [Measure.infinitePi_map_pi _ (f := fun _ ↦ f) (fun _ ↦ hf)]
  simp only [h]

private theorem commute (T : Rot d) (n : ℕ) :
    post T ∘ (polygonal n ∘ streamSteps) = (polygonal n ∘ streamSteps) ∘
      (fun x : GaussianStream d ↦ fun i ↦ T (x i)) := by
  funext x
  ext t : 1
  change lift T ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, ramp n i t • streamSteps x i) =
    (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, ramp n i t • streamSteps (fun j ↦ T (x j)) i
  rw [map_smul,map_sum]
  simp only [map_smul]
  rfl

theorem piece_post (T : Rot d) :
    (standard d : Measure (Piece d)).map (post T) = standard d := by
  let S := (1 : Matrix (Fin d) (Fin d) ℝ)
  let Y := fun x : GaussianStream d ↦ fun i ↦ T (x i)
  have hy : Measurable Y := measurable_pi_iff.mpr (fun i ↦ T.continuous.measurable.comp
    (measurable_pi_apply i))
  have hs : (streamLaw S : Measure (GaussianStream d)).map Y = streamLaw S := by
    refine iid_post T.continuous.measurable ?_
    unfold S
    rw [multivariateGaussian_zero_one,stdGaussian_map]
  have hm := (post_cont T ↥unitInterval).measurable
  have he (j : ℕ) : (dyadicLaw (streamLaw S) streamSteps j).map (post T) =
      dyadicLaw (streamLaw S) streamSteps j := by
    apply Subtype.ext
    have hg := (polygonal_measurable (2^j)).comp (stream_iid S).measurable
    change ((streamLaw S : Measure (GaussianStream d)).map (polygonal (2^j) ∘ streamSteps)).map
      (post T) = (streamLaw S : Measure (GaussianStream d)).map (polygonal (2^j) ∘ streamSteps)
    rw [Measure.map_map hm hg,commute,← Measure.map_map hg hy,hs]
  have hl := (stream_iid S).dyadic_invariance (wiener_spec S)
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl
    (post_cont T ↥unitInterval)
  simp_rw [he] at hh
  exact congrArg (fun μ : ProbabilityMeasure (Piece d) ↦ (μ : Measure (Piece d)))
    (tendsto_nhds_unique hh hl)

theorem path_post (T : Rot d) : (Law (standard d)).map (post T) = Law (standard d) := by
  let Y := fun w : Tape d ↦ fun i ↦ post T (w i)
  have hy : Measurable Y := measurable_pi_iff.mpr (fun i ↦ (post_cont T ↥unitInterval).measurable.comp
    (measurable_pi_apply i))
  have hs : (tapes (standard d)).map Y = tapes (standard d) :=
    iid_post (post_cont T ↥unitInterval).measurable (piece_post T)
  have he : post T ∘ stitch = stitch ∘ Y := by
    funext w
    ext t : 1
    change lift T (raw w t) = raw (Y w) t
    unfold raw part
    rw [map_sum]
    simp only [map_sub]
    rfl
  rw [Law,Measure.map_map (post_cont T ℝ≥0).measurable stitch_meas,he,
    ← Measure.map_map stitch_meas hy,hs]

#print axioms piece_post
#print axioms path_post
end
end KiwiLean.P5e.Cone.Caps
