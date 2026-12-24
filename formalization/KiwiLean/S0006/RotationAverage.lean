import KiwiLean.S0006.NearSpan
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

namespace KiwiLean.S0006
open scoped InnerProductSpace ENNReal
open Set MeasureTheory MeasureTheory.Measure Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma nearSpan_isometry (f : E ≃ₗᵢ[ℝ] E) (δ : ℝ) (e x y : E) :
    NearSpan δ (f e) (f x) (f y) ↔ NearSpan δ e x y := by
  simp only [NearSpan,← map_smul,← map_add,← map_sub,LinearIsometryEquiv.norm_map]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma nearSpan_scale (t : ℝ) (ht : 0 < t) (δ : ℝ) (e x y : E) :
    NearSpan δ (t • e) x y ↔ NearSpan δ e x y := by
  unfold NearSpan
  constructor
  · rintro ⟨a,b,hab⟩
    refine ⟨t⁻¹*a,t⁻¹*b,?_⟩
    have heq : t • (e-((t⁻¹*a) • x+(t⁻¹*b) • y)) = t • e-(a • x+b • y) := by
      rw [smul_sub,smul_add,smul_smul,smul_smul,← mul_assoc,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,one_mul]
    rw [← heq,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hab
    exact (mul_lt_mul_iff_right₀ ht).mp (by convert hab using 1; ring)
  · rintro ⟨a,b,hab⟩
    refine ⟨t*a,t*b,?_⟩
    rw [← smul_smul,← smul_smul,← smul_add,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    convert mul_lt_mul_of_pos_left hab ht using 1; ring

lemma ballUniform_preserving (r : ℝ) (f : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving f (ballUniform r E) (ballUniform r E) := by
  let B := closedBall (0:E) r
  have hB : f ⁻¹' B = B := by ext x; simp [B,mem_closedBall,dist_zero_right]
  have hf := f.measurePreserving
  have hm := Measure.restrict_map (μ := (volume : Measure E)) hf.measurable (s := B) isClosed_closedBall.measurableSet
  change _ = (volume.restrict (f ⁻¹' B)).map f at hm
  rw [hB,hf.map_eq] at hm
  refine ⟨hf.measurable,?_⟩
  rw [ballUniform,uniformIn,Measure.map_smul _ hf.measurable.aemeasurable,← hm]

/-- Rotation invariance of the sampled pair law. -/
lemma nearPair_isometry_mass (r δ : ℝ) (f : E ≃ₗᵢ[ℝ] E) (e : E) (hr : 0 < r) :
    (ballUniform r E).prod (ballUniform r E) (nearPair δ (f e)) =
      (ballUniform r E).prod (ballUniform r E) (nearPair δ e) := by
  have : IsProbabilityMeasure (ballUniform r E) := ballUniform_prob r hr
  have hf := ballUniform_preserving r f
  have hp := hf.prod hf
  have hpre : Prod.map f f ⁻¹' nearPair δ (f e) = nearPair δ e := by
    ext ⟨x,y⟩
    exact nearSpan_isometry f δ e x y
  have hh := hp.measure_preimage (s := nearPair δ (f e)) (nearPair_measurable δ (f e)).nullMeasurableSet
  rw [hpre] at hh
  exact hh.symm

/-- For nonzero w, the near-span probability is independent of w's direction
and length. This makes its evaluation possible by averaging over the entire
ball rather than introducing a Grassmannian Haar law. -/
lemma nearPair_same_mass (r δ : ℝ) (hr : 0 < r) (e w : E) (he : ‖e‖=1) (hw : w≠0) :
    (ballUniform r E).prod (ballUniform r E) (nearPair δ w) =
      (ballUniform r E).prod (ballUniform r E) (nearPair δ e) := by
  let u := (‖w‖⁻¹:ℝ) • w
  have hu : ‖u‖=1 := normalise_unit w hw
  let f := (ℝ ∙ (e-u))ᗮ.reflection
  have hf : f e = u := Submodule.reflection_sub (he.trans hu.symm)
  have heq : nearPair δ u = nearPair δ w := by
    ext ⟨x,y⟩
    exact nearSpan_scale _ (inv_pos.mpr (norm_pos_iff.mpr hw)) δ w x y
  rw [← heq,← hf]
  exact nearPair_isometry_mass r δ f e hr

/-- Rotation averaging of the exact relative tube bound, with independent
uniform-volume points on a ball. Includes all degenerate (rank 0 or 1) spans. -/
theorem nearPair_ball_probability [Nontrivial E] (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ ≤ 1) (e : E) (he : ‖e‖=1) :
    (ballUniform r E).prod (ballUniform r E) (nearPair δ e) ≤
      ENNReal.ofReal ((2:ℝ)^(Module.finrank ℝ E)*δ^(Module.finrank ℝ E-2)) := by
  let μ := ballUniform r E
  have : IsProbabilityMeasure μ := ballUniform_prob r hr
  have hzero : μ ({0}:Set E)=0 := by
    change (ballUniform r E) {0}=0
    rw [ballUniform,uniformIn,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_singleton (0:E))]
    have hm : volume (({0}:Set E) ∩ closedBall 0 r) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans (by simp)) bot_le
    rw [hm,mul_zero]
  have hae : ∀ᵐ w ∂μ, w≠(0:E) := by rw [ae_iff]; simp [hzero]
  have hconstant : (fun w : E => (μ.prod μ) (Prod.mk w ⁻¹' nearTriple δ)) =ᵐ[μ]
      fun _ => (μ.prod μ) (nearPair δ e) := by
    filter_upwards [hae] with w hw
    exact nearPair_same_mass r δ hr e w he hw
  have havg : (μ.prod (μ.prod μ)) (nearTriple δ) = (μ.prod μ) (nearPair δ e) := by
    rw [prod_apply (nearTriple_open δ).measurableSet,lintegral_congr_ae hconstant,lintegral_const,measure_univ,mul_one]
  change (μ.prod μ) (nearPair δ e) ≤ _
  rw [← havg,prod_apply_symm (nearTriple_open δ).measurableSet]
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal ((2:ℝ)^(Module.finrank ℝ E)*δ^(Module.finrank ℝ E-2)) ∂(μ.prod μ) :=
      lintegral_mono fun p => nearDirections_bound r δ hr hδ hδ' p.1 p.2
    _ = _ := by simp

end KiwiLean.S0006
