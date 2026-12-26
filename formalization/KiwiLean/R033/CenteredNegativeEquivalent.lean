import KiwiLean.R033.CenteredBenchmark

/-! An equivalent with a strictly positive constant, relative to a fixed Gaussian window. The constant may depend on the coefficient law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem centered_negative_equivalent (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k : ℕ =>
      (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree (2*k)) /
      centeredBenchmark F (2*k)) atTop (𝓝 c) := by
  obtain ⟨C,cp,W,wp,ind,raw,_,noise,I,good⟩ :=
    raw_physical_Kac_family F ν (centered_memLp_two m2) m0 m2
      (lt_trans (by norm_num : (0:ℝ) < 3) hg) mom
  let : IsProbabilityMeasure W := wp
  let d := fun k : ℕ => 2*(k+2)
  have grow : Tendsto d atTop atTop := tendsto_atTop_mono
    (fun k => show k ≤ d k by unfold d; omega) tendsto_id
  have even (k) : Even (d k) := ⟨k+2,by unfold d; omega⟩
  have wide (k) : 4 ≤ d k := by unfold d; omega
  obtain ⟨c,pos,lim⟩ := centered_reference_ratio F ν (centered_memLp_two m2) m0 m2
    W raw ind noise good hg cp I grow even wide zero_lt_one
    (fun _ hl => initial_mark_limits F W ind noise grow hl 1)
  refine ⟨c,pos,(tendsto_add_atTop_iff_nat 2).mp ?_⟩
  apply lim.congr
  intro k
  rw [centeredBenchmark_eq W ind noise]

#print axioms centered_negative_equivalent
end KiwiLean.R033
