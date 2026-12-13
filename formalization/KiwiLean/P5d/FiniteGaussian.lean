import KiwiLean.P5d.CanonicalBrownian
import KiwiLean.P5d.ExponentUpper
import KiwiLean.P5d.WordMean

/-! Explicit finite Gaussian integrals, and their interpretations both
as expectations on the Gaussian stream and on a uniform Wiener grid. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

variable {d m N : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)

def stepLaw : ProbabilityMeasure (VectorD d) :=
  ⟨(multivariateGaussian 0 S).map (EuclideanSpace.equiv (Fin d) ℝ),inferInstance⟩

theorem step_law (n : ℕ) :
    HasLaw (fun ω : GaussianStream d ↦ streamSteps ω n) (stepLaw S : Measure (VectorD d))
      (streamLaw S : Measure (GaussianStream d)) := by
  have he : HasLaw (EuclideanSpace.equiv (Fin d) ℝ) (stepLaw S : Measure (VectorD d))
      (multivariateGaussian 0 S) := ⟨by fun_prop,rfl⟩
  exact he.comp (stream_eval S n)

theorem step_matching :
    MatchingGaussian streamSteps (streamLaw S : Measure (GaussianStream d)) id
      (stepLaw S : Measure (VectorD d)) := by
  have hG : IsGaussian (stepLaw S : Measure (VectorD d)) := by
    change IsGaussian ((multivariateGaussian 0 S).map (EuclideanSpace.equiv (Fin d) ℝ))
    infer_instance
  intro L
  let G := (stepLaw S : Measure (VectorD d))
  have hl : HasLaw L (G.map L) G := ⟨L.continuous.measurable.aemeasurable,rfl⟩
  have hm := (hl.comp (step_law S 0)).variance_eq
  rw [variance_id_map L.continuous.measurable.aemeasurable] at hm
  have hz : (∫ x, L x ∂G) = 0 := by
    have hc := (stream_iid S).vector_memLp.integrable (by norm_num)
    exact ((step_law S 0).integral_comp L.continuous.measurable.aestronglyMeasurable).symm.trans
      ((L.integral_comp_comm hc).trans
        ((congrArg L (stream_iid S).vector_center).trans (map_zero L)))
  refine ⟨L.continuous.measurable.aemeasurable,?_⟩
  change G.map L = gaussianReal 0 (variance
    (L ∘ fun ω ↦ streamSteps ω 0) (streamLaw S : Measure (GaussianStream d))).toNNReal
  rw [hm,IsGaussian.map_eq_gaussianReal,hz]

theorem wiener_grid (m : ℕ) : meshLaw m (wiener S) = gridLaw (stepLaw S) m :=
  tendsto_nhds_unique ((stream_iid S).fixed_mesh_clt (wiener_spec S) m)
    ((stream_iid S).block_grid_limit (step_matching S) m)

/-- The integral involves just N independent Gaussian vectors. The
subsequence still uses positions 0 through N−1, excluding the last step. -/
def finiteGaussian (F : ℕ → (ℕ → VectorD d) → ℕ) (N : ℕ) :=
  ∫ v, (F N (extendWord v):ℝ) ∂packet (stepLaw S) N

variable {F : ℕ → (ℕ → VectorD d) → ℕ}

theorem finiteGaussian_integrable (hF : WordScore F) (N : ℕ) :
    Integrable (fun v ↦ (F N (extendWord v):ℝ)) (packet (stepLaw S) N) :=
  hF.integrable (extendWord_measurable N) N

theorem finiteGaussian_stream (hF : WordScore F) (N : ℕ) :
    finiteGaussian S F N = wordMean F streamSteps
      (streamLaw S : Measure (GaussianStream d)) N := by
  let T (ω : GaussianStream d) (i : Fin N) := streamSteps ω i.val
  have hm : Measurable T := measurable_pi_iff.mpr (fun i ↦
    (measurable_pi_apply i.val).comp (stream_iid S).measurable)
  have he : HasLaw T (packet (stepLaw S) N) (streamLaw S : Measure (GaussianStream d)) := by
    refine ⟨hm.aemeasurable,?_⟩
    have hw := ((stream_iid S).word N).independent.map_fun_eq_pi_map
      (fun i : Fin N ↦ (step_law S i.val).aemeasurable)
    exact hw.trans (congrArg Measure.pi (funext fun i : Fin N ↦ (step_law S i.val).map_eq))
  unfold finiteGaussian
  rw [← he.integral_comp (finiteGaussian_integrable S hF N).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall (fun ω ↦
    congrArg (fun n : ℕ ↦ (n:ℝ)) (hF.eval_window (streamSteps ω) N)))

def normalizedWord (m : ℕ) (f : WalkPath d) := extendWord (fun b ↦ normalizedIncrement m b f)

theorem normalizedWord_measurable (m : ℕ) : Measurable (normalizedWord (d := d) m) :=
  (extendWord_measurable _).comp (measurable_pi_iff.mpr (normalizedIncrement_measurable m))

theorem finiteGaussian_path (hF : WordScore F) (m : ℕ) :
    finiteGaussian S F (m+1) = ∫ f, (F (m+1) (normalizedWord m f):ℝ)
      ∂(wiener S : Measure (WalkPath d)) := by
  have he : HasLaw (fun f b ↦ normalizedIncrement m b f) (packet (stepLaw S) (m+1))
      (wiener S : Measure (WalkPath d)) :=
    ⟨(measurable_pi_iff.mpr (normalizedIncrement_measurable m)).aemeasurable,
      increment_packet (wiener_grid S m)⟩
  exact (he.integral_comp (finiteGaussian_integrable S hF (m+1)).aestronglyMeasurable).symm

theorem normalized_node {f : WalkPath d} (hf : f 0 = 0) {i : ℕ} (hi : i < m+1) :
    extendWord (meshSample m f) i =
      (Real.sqrt (m+1:ℕ))⁻¹ • walk (normalizedWord m f) i := by
  rw [extendWord,dite_eq_left (show i < m+2 by omega),← primitive_path m hf]
  rfl

theorem normalized_weak_le {f : WalkPath d} (hf : f 0 = 0) (m : ℕ) :
    weakLis (m+1) (normalizedWord m f) ≤ count (m+1) f := by
  obtain ⟨s,hs,hc,he⟩ := chain_attained (· ≤ ·) (m+1) (walk (normalizedWord m f))
  have hmem (i : ℕ) (hi : i ∈ s) : i < m+1 := mem_range.mp (hs hi)
  have hx (i : ℕ) (hi : i ∈ s) : f (boundary (m+1) i) =
      (Real.sqrt (m+1:ℕ))⁻¹ • walk (normalizedWord m f) i := by
    have hh := normalized_node hf (hmem i hi)
    rw [extendWord,dite_eq_left (show i < m+2 by have := hmem i hi; omega),meshSample,
      meshNode_boundary] at hh
    exact hh
  refine he.symm.trans_le (le_optimum hs (show Hits (m+1) f s from
    ⟨boundary (m+1),?_,?_⟩))
  · intro i hi
    have hh := blockTime_cell (Nat.succ_pos m) ⟨i,hmem i hi⟩ 0
    rw [blockTime_zero] at hh
    exact hh
  · intro i hi j hj hij
    rw [hx i hi,hx j hj]
    exact fun r ↦ mul_le_mul_of_nonneg_left (hc _ hi _ hj hij r)
      (by positivity : 0 ≤ (Real.sqrt (m+1:ℕ))⁻¹)

theorem finiteGaussian_bounds (m : ℕ) :
    finiteGaussian S strictLis (m+1) ≤ finiteGaussian S weakLis (m+1) ∧
    finiteGaussian S weakLis (m+1) ≤ cellMean (m+1) (wiener S) := by
  refine ⟨integral_mono (finiteGaussian_integrable S (strict_wordScore d) (m+1))
    (finiteGaussian_integrable S (weak_wordScore d) (m+1))
    (fun v ↦ Nat.cast_le.mpr (strict_le_weak _ _)),?_⟩
  rw [finiteGaussian_path S (weak_wordScore d)]
  apply integral_mono_ae ((weak_wordScore d).integrable (normalizedWord_measurable m) (m+1))
    (count_integrable _ (count_le _) (fun j ↦ (count_closed _ j).measurableSet))
  filter_upwards [(wiener_spec S).start] with f hf
  exact Nat.cast_le.mpr (normalized_weak_le hf m)

#print axioms wiener_grid
#print axioms finiteGaussian_stream
#print axioms finiteGaussian_bounds
end
end KiwiLean.P5d
