import KiwiLean.S0005.CutCanonical
import KiwiLean.S0005.CutInitial
import KiwiLean.S0005.CutLocalProof

/-! # Brownian cut times accumulate at the terminal time -/
noncomputable section
namespace KiwiLean.S0005.Ends
open MeasureTheory Set Filter Topology Cut
set_option autoImplicit false

theorem reverse_cuts (w : PathSpace)
    (h : InitialCuts (fun u => reverse readPath u w)) : CutTimes w := by
  intro absent
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhdsWithin_iff.mp absent
  obtain ⟨t,ht,small,d⟩ := h ε pos
  let s : unitInterval := ⟨1-t,by constructor <;> linarith [ht.1,ht.2]⟩
  have sl : s < 1 := show 1-t < 1 by linarith [ht.1]
  have close : dist s 1 < ε := by
    change dist (1-t) (1:ℝ) < ε
    simpa [Real.dist_eq,abs_of_pos ht.1] using small
  apply ball (show s ∈ Metric.ball 1 ε ∩ Iio (1:unitInterval) from ⟨close,sl⟩)
  intro u v us sv eq
  have a : (u:ℝ) ≤ 1-t := us
  have b : 1-t ≤ (v:ℝ) := sv
  have e (x : unitInterval) : reverse readPath (1-x) w = readPath 1 w - w x := by
    unfold reverse
    rw [sub_sub_cancel]
    simp only [readPath,projIcc_val]
  have p := d (1-v) ⟨sub_nonneg.mpr v.2.2,by linarith⟩
    (1-u) ⟨by linarith,sub_le_self _ u.2.1⟩ (by simp only [e,eq])
  exact ⟨Subtype.ext (show (u:ℝ) = 1-t by linarith [p.2]),
    Subtype.ext (show (v:ℝ) = 1-t by linarith [p.1])⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {W : ℝ → Ω → ℂ} {w : Ω → PathSpace}

theorem terminal_cuts (h : Brownian μ W) (m : Measurable w)
    (ver : ∀ᵐ ω ∂μ, ∀ t : unitInterval, w ω t = W t ω) :
    ∀ᵐ f ∂μ.map w, CutTimes f := by
  have : IsProbabilityMeasure (μ.map w) := ⟨by rw [Measure.map_apply m MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have r := (read_brownian h m ver).reverse
  exact ((local_cut r).initial r).mono reverse_cuts

theorem endpoint_of_simple_cuts (h : Brownian μ W) (m : Measurable w)
    (ver : ∀ᵐ ω ∂μ, ∀ t : unitInterval, w ω t = W t ω)
    (simple : ∀ᵐ f ∂μ.map w, SimpleCuts f) :
    ∃ D : AngularLaw → ℂ, @Measurable _ _ (borel AngularLaw) _ D ∧
      ∀ᵐ ω ∂μ, D (angular (fun t => W t ω)) = W 1 ω :=
  h.recover_of_cut_properties m ver simple (terminal_cuts h m ver)

#print axioms terminal_cuts
#print axioms endpoint_of_simple_cuts
end KiwiLean.S0005.Ends
