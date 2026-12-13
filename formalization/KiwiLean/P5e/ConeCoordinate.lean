import KiwiLean.P5e.ConeNormal
import KiwiLean.P5e.ConeDual

/-! Obtain two independent standard coordinates, the first one
strictly positive on all nonzero cone directions, directly for any
positive definite covariance matrix. -/
namespace KiwiLean.P5e.Squash
open MeasureTheory ProbabilityTheory KiwiLean.P5d Pieces Matrix Metric
noncomputable section

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {K : Set (VectorD d)}

def endpointLaw (S : Matrix (Fin d) (Fin d) ℝ) :=
  (wiener S : Measure (WalkPath d)).map (fun f ↦ f 1)

instance (S : Matrix (Fin d) (Fin d) ℝ) : IsProbabilityMeasure (endpointLaw S) :=
  ⟨by rw [endpointLaw,Measure.map_apply (continuous_eval_const (1 : ↥unitInterval)).measurable
    MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem endpoint_proj (S : Matrix (Fin d) (Fin d) ℝ) (L : StrongDual ℝ (VectorD d)) :
    (endpointLaw S).map L = gaussianReal 0 (ProbabilityTheory.variance
      (fun ω : GaussianStream d ↦ L (streamSteps ω 0)) (streamLaw S : Measure (GaussianStream d))).toNNReal := by
  have hw : (fun w : WalkPath d ↦ w 1) =ᵐ[(wiener S : Measure (WalkPath d))]
      normalizedIncrement 0 0 := by
    filter_upwards [(wiener_spec S).start] with w hw
    have he : meshNode 0 (0 : Fin (0+1)).succ = 1 := by
      apply Subtype.ext
      norm_num [meshNode]
    have hz : meshNode 0 (0 : Fin (0+1)).castSucc = 0 := by
      apply Subtype.ext
      norm_num [meshNode]
    simp only [normalizedIncrement,meshSample,he,hz,hw]
    simp
  rw [endpointLaw,Measure.map_congr hw,
    Measure.map_map L.continuous.measurable (normalizedIncrement_measurable 0 0)]
  exact ((wiener_spec S).gaussian 0 0 L).map_eq

theorem standardizable (S : Matrix (Fin d) (Fin d) ℝ) : Standardizable (endpointLaw S) := by
  intro L
  rw [← variance_id_map L.continuous.measurable.aemeasurable,endpoint_proj,
    variance_id_gaussianReal,Real.toNNReal_coe]

theorem nonsingular (hs : S.PosDef) : Nonsingular (endpointLaw S) := by
  intro L hn
  have hh : 0 < ProbabilityTheory.variance (fun ω : GaussianStream d ↦ L (streamSteps ω 0))
      (streamLaw S : Measure (GaussianStream d)) := by
    rw [(stream_iid _).variance_matrix,stream_covariance hs.posSemidef]
    exact hs.dotProduct_mulVec_pos (weights_ne_zero hn)
  rw [← variance_id_map L.continuous.measurable.aemeasurable,endpoint_proj,
    variance_id_gaussianReal,Real.coe_toNNReal _ hh.le]
  exact hh

theorem nonzero_mem (hd : 2 ≤ d) (hi : (interior K).Nonempty) : ∃ x ∈ K, x ≠ 0 := by
  obtain ⟨x,hx⟩ := hi
  by_cases hz : x = 0
  · subst x
    have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hh : ‖(ε/2) • (1:VectorD d)‖ = ε/2 := by
      rw [norm_smul,norm_one,mul_one,Real.norm_of_nonneg (by positivity)]
    refine ⟨_,he (show (ε/2) • (1:VectorD d) ∈ ball 0 ε from ?_),?_⟩
    · rw [mem_ball,dist_zero_right,hh]
      linarith
    · exact norm_pos_iff.mp (by rw [hh]; positivity)
  · exact ⟨x,interior_subset hx,hz⟩

theorem coordinate (hd : 2 ≤ d) (hs : S.PosDef) (hk : Pointed K)
    (hi : (interior K).Nonempty) :
    ∃ U V : StrongDual ℝ (VectorD d), Positive U K ∧
      (wiener S : Measure (WalkPath d)).map (endpoint (U.prod V)) = planar 1 := by
  obtain ⟨f,hf⟩ := hk.positive
  obtain ⟨x,hx,hn⟩ := nonzero_mem hd hi
  have he : f ≠ 0 := fun he ↦ (hf x hx hn).ne' (by rw [he]; rfl)
  obtain ⟨c,hc,hu⟩ := standardize (standardizable S) (nonsingular hs) he
  obtain ⟨V,hV⟩ := orthogonal hd (standardizable S) (nonsingular hs) _ hu
  refine ⟨c • f,V,fun y hy hy' ↦ mul_pos hc (hf y hy hy'),?_⟩
  rw [endpointLaw,Measure.map_map ((c • f).prod V).continuous.measurable
    (continuous_eval_const _).measurable] at hV
  exact hV

#print axioms coordinate
end
end KiwiLean.P5e.Squash