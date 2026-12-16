import KiwiLean.R403SectionMotion
import KiwiLean.R403SpectralBands

/-! # R403 Part II §3: the actual half-space as a one-parameter cut -/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Cotlar
open Trace
variable {E H L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]

def backward (h : E →L[ℝ] ℝ) : E := -(InnerProductSpace.toDual ℝ E).symm h

omit [MeasurableSpace E] [BorelSpace E] in
lemma backward_apply (h : E →L[ℝ] ℝ) (x : E) : inner ℝ x (backward h) = -h x := by
  rw [real_inner_comm,backward,inner_neg_left,InnerProductSpace.toDual_symm_apply]

theorem real_cut {Y : E → H →L[ℂ] H} {Q : H →L[ℂ] H}
    (h : E →L[ℝ] ℝ) (c : ℝ)
    (hm : ∀ x, ∃ μ : Measure E, IsFiniteMeasure μ ∧ (μ {z | h z < c}).toReal = ‖Q x‖ ^ 2 ∧
      ∀ y, charFun μ y = ⟪x,Y y x⟫) :
    Cut (fun t : ℝ ↦ tone c t • Y (t • backward h)) Q (Ioi 0) := by
  intro x
  obtain ⟨μ,hμ,hq,hc⟩ := hm x
  let f (z : E) := c - h z
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨μ.map f,inferInstance,?_,?_⟩
  · rw [Measure.map_apply hf measurableSet_Ioi,
      show f ⁻¹' Ioi 0 = {z | h z < c} by ext; simp [f]]
    exact hq
  · intro t
    rw [smul_apply,inner_smul_right,← hc,charFun_apply_real,charFun_apply,
      integral_map hf.aemeasurable (by fun_prop), ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun z ↦ ?_
    dsimp only [tone, f]
    rw [← Complex.exp_add,real_inner_smul_right,backward_apply]
    push_cast
    ring_nf

theorem shifted_halfline [CompleteSpace H] [SeparableSpace H]
    {P : Set E → H →L[ℂ] H} {T : E → H →L[ℂ] H} {l : L →L[ℝ] E}
    {Y : E → EndSec L H} {Q : EndSec L H}
    (hp : ∀ B, MeasurableSet B → IsStarProjection (P B)) (ht : HasMoments P T)
    (hy : ∀ y, Acts (Y y) (twistedTranslation l T y))
    {h : E →L[ℝ] ℝ} {c : ℝ}
    (hq : Acts Q (fun s ↦ P (frequencyShift l {z | h z < c} s))) :
    Cut (fun t : ℝ ↦ tone c t • Y (t • backward h)) Q (Ioi 0) ∧ IsStarProjection Q := by
  have hb : MeasurableSet {z | h z < c} := measurableSet_lt h.continuous.measurable measurable_const
  exact ⟨real_cut h c (twisted_moments (ht.spectral hp) (fun _ m ↦ (hp _ m).isSelfAdjoint)
    ht l hb hq hy), hq.projection (fun _ ↦ hp _ (hb.preimage (by fun_prop)))⟩

#print axioms shifted_halfline
end KiwiLean.R403.Cotlar
