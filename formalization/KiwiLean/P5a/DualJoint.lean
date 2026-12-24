import KiwiLean.P5a.DualCenter
import KiwiLean.P5a.DualLaw
import KiwiLean.P5a.DualSite
import KiwiLean.P5a.UpperReduction

/-! A common event chain for a centered walk and a symmetric skeleton,
with uniform linear expected duration. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {R : ℝ}

theorem centered_proposals (hx : CenteredWalk X μ) (hz : ∀ᵐ ω ∂μ, X 0 ω ≠ 0) :
    ∃ π : Measure Proposal, IsProbabilityMeasure π ∧ (∀ᵐ p ∂π, live p) ∧
      singleLaw π = μ.map (X 0) := by
  have : IsProbabilityMeasure μ := hx.indep.isProbabilityMeasure
  have hm : AEMeasurable (X 0) μ := (hx.meas 0).aemeasurable
  refine proposals ?_ ?_ ?_
  · exact (integrable_map_measure measurable_id.aestronglyMeasurable hm).mpr
      (hx.square.integrable (by norm_num))
  · exact (integral_map hm measurable_id.aestronglyMeasurable).trans hx.centered
  · exact (ae_map_iff hm (measurableSet_singleton (0:ℝ)).compl).mpr hz

theorem coupling (hx : CenteredWalk X μ) (hz : ∀ᵐ ω ∂μ, X 0 ω ≠ 0) (hr : 0 < R) :
    ∃ (π : Measure Proposal) (C : ℝ), IsProbabilityMeasure π ∧ 0 < C ∧
      (∀ᵐ p ∂π, live p) ∧ ∀ N : ℕ,
      IdentDistrib (output R N) (sample X) (source π) μ ∧
      (∀ w : ℕ → Bool, (source π).real (spells R N w) = (1/2:ℝ)^N) ∧
      Integrable (fun ω ↦ (time R N ω : ℝ)) (source π) ∧
      (∫ ω, (time R N ω : ℝ) ∂source π) ≤ C * ((N:ℝ)+1) ∧
      ∀ᵐ ω ∂source π, ¬ active (path R N (time R N ω) ω) ∧ ∀ i ≤ time R N ω,
        walk (output R N ω) (logbook R N i ω).2.2.1 + gap (logbook R N i ω) = pos R N i ω ∧
        ∀ w, ω ∈ spells R N w →
          pos R N i ω = site R N w (remain (path R N i ω)) + offset R (path R N i ω) := by
  have : IsProbabilityMeasure μ := hx.indep.isProbabilityMeasure
  obtain ⟨π,hπ,hp,he⟩ := centered_proposals hx hz
  obtain ⟨C,hC,hclock⟩ := clock hp hr
  refine ⟨π,C,hπ,hC,hp,fun N ↦ ⟨?_,word_probability hp hr N,(hclock N).1,(hclock N).2,?_⟩⟩
  · refine ⟨(output_meas R N).aemeasurable,hx.toIID.sample_meas.aemeasurable,?_⟩
    have hh : μ.map (sample X) = Measure.infinitePi (fun i ↦ μ.map (X i)) :=
      hx.indep.map_fun_eq_infinitePi_map hx.meas
    rw [output_law hp hr,hh]
    exact congrArg Measure.infinitePi (funext fun i ↦ he.trans (hx.law 0 i).map_eq)
  · filter_upwards [terminates hp hr N,ae_all_iff.mpr (live_slot hp)] with ω hw ha
    exact ⟨(stopping hw).1,fun i hi ↦
      ⟨(same_path hr N ha i hi).2,fun _ h ↦ (tracks h i hi).2.2⟩⟩

#print axioms coupling
end
end KiwiLean.P5a.Crossing.Dual
