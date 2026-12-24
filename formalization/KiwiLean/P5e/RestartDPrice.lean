import KiwiLean.P5e.RestartDCone

namespace KiwiLean.P5e.RestartD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {t : ℝ}

/-- The dilation carrying horizon t to horizon 1 carries a target
translated by v to the same cone translated by v/√t. -/
theorem target_scale (T : VectorD d →L[ℝ] E) (v : E)
    (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K, a • x ∈ K)
    (ht : 0 < t) (x : Path d) (u : ℝ≥0) :
    scale t.toNNReal x u ∈ target T ((√t)⁻¹ • v) K ↔
      x (t.toNNReal*u) ∈ target T v K := by
  change T (scale t.toNNReal x u) - (√t)⁻¹ • v ∈ K ↔ T (x (t.toNNReal*u)) - v ∈ K
  rw [scale_apply,Real.coe_toNNReal t ht.le,map_smul,← smul_sub]
  refine ⟨fun h => ?_,hsmul (√t)⁻¹ (by positivity) _⟩
  have he := hsmul _ (Real.sqrt_nonneg t) _ h
  rwa [smul_inv_smul₀ (by positivity)] at he

theorem survives_scale (T : VectorD d →L[ℝ] E) (v : E)
    (hK : IsClosed K) (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K, a • x ∈ K)
    (ht : 0 < t) :
    scale t.toNNReal ⁻¹' survives T ((√t)⁻¹ • v) K 1 = survives T v K t := by
  have hr := Real.toNNReal_pos.mpr ht
  ext x
  change ENNReal.ofReal 1 < hit (target T ((√t)⁻¹ • v) K) (scale t.toNNReal x) ↔
    (↑t.toNNReal : ℝ≥0∞) < hit (target T v K) x
  rw [ENNReal.ofReal_one,← ENNReal.coe_one,← not_le,← not_le,
    hit_le_iff (target_closed T _ hK),hit_le_iff (target_closed T v hK)]
  apply not_congr
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨_,mul_le_of_le_one_right (show 0 ≤ t.toNNReal from bot_le) hu,
      (target_scale T v hsmul ht x u).mp h⟩
  · rintro ⟨s,hs,h⟩
    refine ⟨s/t.toNNReal,(div_le_one hr).mpr hs,(target_scale T v hsmul ht x _).mpr ?_⟩
    rwa [mul_div_cancel₀ _ hr.ne']

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)}

theorem survives_map (hB : BrownianMesh X μ B) (T : VectorD d →L[ℝ] E) (v : E)
    (hK : IsClosed K) (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K, a • x ∈ K)
    (ht : 0 < t) :
    ((Law B).restrict (survives T v K t)).map (scale t.toNNReal) =
      (Law B).restrict (survives T ((√t)⁻¹ • v) K 1) := by
  rw [← survives_scale T v hK hsmul ht,
    ← Measure.restrict_map (scale_meas (d := d) _) (survives_known T _ hK 1).1,
    scale_map hB (Real.toNNReal_pos.mpr ht)]

variable [MeasurableSpace E] [BorelSpace E]

theorem killed_scale (hB : BrownianMesh X μ B) (T : VectorD d →L[ℝ] E) (v : E)
    (hK : IsClosed K) (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K, a • x ∈ K)
    (ht : 0 < t) :
    Cone.killed (Law B) (project T) v (survives T v K) t =
      ((Law B).restrict (survives T ((√t)⁻¹ • v) K 1)).map
        (fun x => project T 1 x - (√t)⁻¹ • v) := by
  have hf : Continuous (fun x : Path d => project T 1 x - (√t)⁻¹ • v) :=
    (T.continuous.comp (continuous_eval_const _)).sub continuous_const
  have he : (fun x => project T 1 x - (√t)⁻¹ • v) ∘ scale t.toNNReal =
      Cone.endpoint (project T) v t := by
    funext x
    change T (scale t.toNNReal x (1:ℝ).toNNReal) - (√t)⁻¹ • v =
      (√t)⁻¹ • (T (x t.toNNReal) - v)
    rw [show (1:ℝ).toNNReal = 1 by simp,scale_apply,mul_one,Real.coe_toNNReal t ht.le,
      map_smul,smul_sub]
  rw [Cone.killed,← survives_map hB T v hK hsmul ht,
    Measure.map_map hf.measurable (scale_meas (d := d) _),he]

/-- A unit-horizon identity for every translated target supplies the
exact weighted killed price. No unproved stopped-law independence is used. -/
theorem killed_price (hB : BrownianMesh X μ B) (T : VectorD d →L[ℝ] E) (v : E)
    (hK : IsClosed K) (hsmul : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K, a • x ∈ K)
    {f : E → ℝ} {p : ℝ} (hf : Continuous f)
    (hhom : ∀ r : ℝ, 0 < r → ∀ z, f (r • z) = r^p*f z)
    (hv : f (-v) = 1)
    (hu : ∀ u : E, (∫ x in survives T u K 1, f (project T 1 x - u) ∂Law B) = f (-u))
    (ht : 0 < t) :
    t^(p/2) * (∫ z, f z ∂Cone.killed (Law B) (project T) v (survives T v K) t) = 1 := by
  have hm : Continuous (fun x : Path d => project T 1 x - (√t)⁻¹ • v) :=
    (T.continuous.comp (continuous_eval_const _)).sub continuous_const
  rw [killed_scale hB T v hK hsmul ht,integral_map hm.measurable.aemeasurable
    hf.measurable.aestronglyMeasurable,hu,← smul_neg,hhom (√t)⁻¹ (by positivity),hv,mul_one,
    Real.inv_rpow (Real.sqrt_nonneg _),Real.rpow_div_two_eq_sqrt p ht.le,
    mul_inv_cancel₀ (by positivity)]

#print axioms survives_map
#print axioms killed_price

end
end KiwiLean.P5e.RestartD
