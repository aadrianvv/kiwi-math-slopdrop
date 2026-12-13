import KiwiLean.P5d.HaarGrid

/-! Haar invariance requires no nonsingularity: every centered
finite-dimensional Gaussian law is preserved by pairwise mixing.
Apply this both to the original and the sheared increment law. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

variable {d m k : ℕ} {μ : Measure (VectorD d)}

def CenteredLaw (μ : Measure (VectorD d)) : Prop :=
  ∀ L : VectorD d →L[ℝ] ℝ, ∃ v : ℝ≥0, μ.map L = gaussianReal 0 v

theorem CenteredLaw.gaussian (h : CenteredLaw μ) : IsGaussian μ := by
  apply isGaussian_of_map_eq_gaussianReal
  intro L
  exact ⟨0,h L⟩

theorem CenteredLaw.mean (h : CenteredLaw μ) (L : VectorD d →L[ℝ] ℝ) :
    ∫ x, L x ∂μ = 0 := by
  obtain ⟨v,hv⟩ := h L
  have he := integral_map (μ := μ) L.continuous.measurable.aemeasurable
    (show Measurable (fun x : ℝ ↦ x) from measurable_id).aestronglyMeasurable
  rw [hv,integral_id_gaussianReal] at he
  exact he.symm

theorem CenteredLaw.linear (h : CenteredLaw μ) (T : VectorD d →L[ℝ] VectorD d) :
    CenteredLaw (μ.map T) := by
  intro L
  rw [Measure.map_map L.continuous.measurable T.continuous.measurable]
  exact h (L.comp T)

theorem CenteredLaw.sheared (h : CenteredLaw μ) (s : ℝ) :
    CenteredLaw (μ.map (shear s)) := by
  let T : VectorD d →L[ℝ] VectorD d := {
    toFun := shear s
    map_add' := by
      intro x y
      funext i
      simp only [shear,Pi.add_apply,sum_add_distrib]
      ring
    map_smul' := by
      intro a x
      funext i
      simp only [shear,Pi.smul_apply,smul_eq_mul,← mul_sum,RingHom.id_apply]
      ring
    cont := by unfold shear; fun_prop }
  exact h.linear T

theorem CenteredLaw.mix_preserving (h : CenteredLaw μ) :
    MeasurePreserving Haar.mix (μ.prod μ) (μ.prod μ) := by
  let _ : IsGaussian μ := h.gaussian
  have he : Haar.mix (d := d) =
      (ContinuousLinearMap.rotation (E := VectorD d) (Real.pi/4)) ∘ Prod.swap := by
    funext p
    have hc : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simp only [Haar.mix,Function.comp_apply,ContinuousLinearMap.rotation_apply,
      Prod.fst_swap,Prod.snd_swap,Real.cos_pi_div_four,Real.sin_pi_div_four,hc,
      neg_smul,smul_add,smul_sub]
    apply Prod.ext <;> dsimp <;> abel
  refine ⟨Haar.mix_measurable,?_⟩
  rw [he,← Measure.map_map (ContinuousLinearMap.rotation _).continuous.measurable
    measurable_swap,Measure.prod_swap]
  exact IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero h.mean _

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

def unitLaw (B : ProbabilityMeasure (WalkPath d)) :=
  (B : Measure (WalkPath d)).map (fun f ↦ f 1)

instance : IsProbabilityMeasure (unitLaw B) := by
  constructor
  have hm : Measurable (fun f : WalkPath d ↦ f 1) := (continuous_eval_const _).measurable
  rw [unitLaw,Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]

theorem BrownianMesh.unit_projection (hB : BrownianMesh X P B) (L : VectorD d →L[ℝ] ℝ) :
    (unitLaw B).map L = gaussianReal 0 (variance (fun ω ↦ L (X ω 0)) P).toNNReal := by
  have hu : (fun f : WalkPath d ↦ f 1) =ᵐ[(B : Measure (WalkPath d))]
      normalizedIncrement 0 0 := by
    filter_upwards [hB.start] with f hf
    have he : meshNode 0 (0 : Fin (0+1)).succ = 1 := by
      apply Subtype.ext
      norm_num [meshNode]
    have hz : meshNode 0 (0 : Fin (0+1)).castSucc = 0 := by
      apply Subtype.ext
      norm_num [meshNode]
    simp only [normalizedIncrement,meshSample,he,hz,hf,sub_zero]
    norm_num
  rw [unitLaw,Measure.map_congr hu,
    Measure.map_map L.continuous.measurable (normalizedIncrement_measurable 0 0)]
  exact (hB.gaussian 0 0 L).map_eq

theorem BrownianMesh.unit_centered (hB : BrownianMesh X P B) :
    CenteredLaw (unitLaw B) :=
  fun L ↦ ⟨_,hB.unit_projection L⟩

def shrink (N : ℕ) (d : ℕ) : VectorD d →L[ℝ] VectorD d :=
  (Real.sqrt N)⁻¹ • ContinuousLinearMap.id ℝ (VectorD d)

theorem BrownianMesh.grid_letter (hB : BrownianMesh X P B) {N : ℕ} (hN : 0 < N) :
    (B : Measure (WalkPath d)).map (fun f ↦ gridWord hN f 0) =
      (unitLaw B).map (shrink N d) := by
  let b : Fin N := ⟨0,hN⟩
  have hm : Measurable (fun f : WalkPath d ↦ f 1) := (continuous_eval_const _).measurable
  have he : (fun f : WalkPath d ↦ gridWord hN f 0) =
      (shrink N d) ∘ (fun f : WalkPath d ↦ f 1) ∘ segment hN b := by
    funext f
    rw [gridWord,segmentWord_val hN f hN]
    rfl
  rw [he,← Measure.map_map (shrink N d).continuous.measurable
    (hm.comp (segment_measurable hN b)),← Measure.map_map hm (segment_measurable hN b),
    hB.segment_map hN b]
  rfl

def BrownianMesh.haar (hB : BrownianMesh X P B) (hm : m+1 = 2^k) (s : ℝ) :
    GridCoding B m s (Haar.Idx k) ((unitLaw B).map (shrink (m+1) d))
      (((unitLaw B).map (shrink (m+1) d)).map (shear s)) := by
  have h := hB.unit_centered.linear (shrink (m+1) d)
  let _ : IsGaussian ((unitLaw B).map (shrink (m+1) d)) := h.gaussian
  let _ : IsGaussian (((unitLaw B).map (shrink (m+1) d)).map (shear s)) :=
    (h.sheared s).gaussian
  exact Haar.coding hm (hB.grid_iid (Nat.succ_pos m)) (hB.grid_letter (Nat.succ_pos m))
    rfl h.mix_preserving (h.sheared s).mix_preserving

#print axioms CenteredLaw.mix_preserving
#print axioms BrownianMesh.haar
end
end KiwiLean.P5d
