import KiwiLean.R033.PrefixInvariantFactor

/-! Only one channel is resampled. The restriction on an independent
second channel contributes a scalar to the first channel's law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal MeasureTheory

theorem independent_conditioned_prefix {Ω X Y V : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace V]
    {W : Measure Ω} [IsProbabilityMeasure W] {γ : Measure X} [IsProbabilityMeasure γ]
    {σ : Measure Y} [IsProbabilityMeasure σ] {ν : Measure V} [IsProbabilityMeasure ν]
    {p : Ω → X × Y} {q : Ω → V}
    (law : MeasurePreserving (fun z => (p z,q z)) W ((γ.prod σ).prod ν))
    {A : Set (X × Y)} {B : Set V} (ma : MeasurableSet A) (mb : MeasurableSet B)
    {E : Set Ω} (ev : E = (fun z => (p z,q z)) ⁻¹' (A ×ˢ B)) :
    prefixUpdateKernel γ A ∘ₘ (ProbabilityTheory.cond W E).map p =
      (ProbabilityTheory.cond W E).map p := by
  let c := (W E)⁻¹ * ν B
  have pm : Measurable p := measurable_fst.comp law.measurable
  have eq : (ProbabilityTheory.cond W E).map p = c • (γ.prod σ).restrict A := by
    ext S ms
    rw [Measure.map_apply pm ms,cond_apply' (pm ms),Measure.smul_apply,
      Measure.restrict_apply ms]
    have decomp : E ∩ p ⁻¹' S = (fun z => (p z,q z)) ⁻¹' ((S ∩ A) ×ˢ B) := by
      rw [ev]
      ext z
      simp only [mem_preimage,mem_prod,mem_inter_iff]
      tauto
    rw [decomp,law.measure_preimage ((ms.inter ma).prod mb).nullMeasurableSet,
      Measure.prod_prod,smul_eq_mul]
    unfold c
    ac_rfl
  rw [eq,Measure.comp_smul,finite_prefix_invariant γ σ A ma]

#print axioms independent_conditioned_prefix
end KiwiLean.R033
