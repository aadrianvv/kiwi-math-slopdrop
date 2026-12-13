import KiwiLean.P5a.DualJoint
import KiwiLean.P5a.DualClock
import KiwiLean.P5a.DualFinite

/-! The same proposal law and constants work simultaneously for all
finite horizons N and every real radius R ≥ 1. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ}

theorem simultaneous (hx : CenteredWalk X μ) (hz : ∀ᵐ ω ∂μ, X 0 ω ≠ 0) :
    ∃ (π : Measure Proposal) (C : ℝ), IsProbabilityMeasure π ∧ 0 < C ∧
      (∀ᵐ p ∂π, live p) ∧ ∀ (R : ℝ), 1 ≤ R → ∀ N : ℕ,
      IdentDistrib (output R N) (sample X) (source π) μ ∧
      (∀ S : Finset (Fin N → Bool),
        (source π).real (⋃ w ∈ S, signEvent R w) = S.card * (1/2:ℝ)^N) ∧
      Integrable (fun ω ↦ (time R N ω : ℝ)) (source π) ∧
      (∫ ω, (time R N ω : ℝ) ∂source π) ≤ C * R^2 * ((N:ℝ)+1) ∧
      ∀ᵐ ω ∂source π, ∃! w : Fin N → Bool, ω ∈ signEvent R w ∧
        ∀ k ≤ N, ∃ i ≤ time R N ω, boundary (path R N i ω) k ∧
          walk (output R N ω) (logbook R N i ω).2.2.1 + gap (logbook R N i ω) =
            site R N (expand w) k := by
  have : IsProbabilityMeasure μ := hx.indep.isProbabilityMeasure
  obtain ⟨π,hπ,hp,he⟩ := centered_proposals hx hz
  obtain ⟨C,hC,hclock⟩ := uniform_clock hp
  refine ⟨π,C,hπ,hC,hp,fun R hR N ↦ ?_⟩
  have hr := zero_lt_one.trans_le hR
  refine ⟨?_,finite_signs hp hr,(hclock R hR N).1,(hclock R hR N).2,?_⟩
  · refine ⟨(output_meas R N).aemeasurable,hx.toIID.sample_meas.aemeasurable,?_⟩
    have hh : μ.map (sample X) = Measure.infinitePi (fun i ↦ μ.map (X i)) :=
      hx.indep.map_fun_eq_infinitePi_map hx.meas
    rw [output_law hp hr,hh]
    exact congrArg Measure.infinitePi (funext fun i ↦ he.trans (hx.law 0 i).map_eq)
  · filter_upwards [complete_words hp hr N,terminates hp hr N,ae_all_iff.mpr (live_slot hp)]
      with ω hw ht ha
    obtain ⟨w,hs,hu⟩ := hw
    refine ⟨w,⟨hs,fun k hk ↦ ?_⟩,fun v hv ↦ hu v hv.1⟩
    obtain ⟨i,hi,hb,hpos⟩ := visit_site hs (stopping ht).1 k hk
    exact ⟨i,hi,hb,(same_path hr N ha i hi).2.trans hpos⟩

#print axioms simultaneous
end
end KiwiLean.P5a.Crossing.Dual
