import KiwiLean.R007.ExactAreaGivenCutsCLT
import Mathlib.MeasureTheory.Measure.Prokhorov
/-! Genuine all-cuts conditioning does not send the original total
area out of a bounded central window. This uses the already proved
conditional Gaussian CLT, not independence of area and the sign path. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
theorem weak_laws_real_tight_box (μ:ℕ→ProbabilityMeasure ℝ){ν:ProbabilityMeasure ℝ}
    (conv:Tendsto μ atTop (𝓝 ν)){ε:ℝ}(ep:0<ε):
    ∃R:ℝ,0<R ∧ ∀n,(μ n:Measure ℝ).real {x:ℝ|R < |x|}≤ε:=by
  let S:=insert ν (range μ)
  have hc:IsCompact S:=conv.isCompact_insert_range
  have tight:=isTightMeasureSet_of_isCompact_closure (S:=S) (by rwa [hc.isClosed.closure_eq])
  obtain ⟨K,kc,small⟩:=isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp tight (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr ep)
  obtain ⟨R,rp,sub⟩:=kc.isBounded.subset_closedBall_lt (0:ℝ) (0:ℝ)
  refine ⟨R,rp,?_⟩;intro n
  have idx:μ n∈S:=mem_insert_of_mem _ (mem_range_self n)
  have cap:((μ n:Measure ℝ) Kᶜ)≤ENNReal.ofReal ε:=small _ ⟨μ n,idx,rfl⟩
  have outside:{x:ℝ|R < |x|}⊆Kᶜ:=by
    intro x hx hK
    have d:=sub hK
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at d
    exact (not_lt_of_ge d) hx
  have H:=ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono outside).trans cap)
  simpa only[Measure.real_def,ENNReal.toReal_ofReal ep.le] using H

theorem actual_area_relative_tail (M:ℕ→ℝ)(d:ℕ→ℕ)(p:∀n,0<M n)(large:Tendsto M atTop atTop)
    {b ε:ℝ}(bp:0<b)(ep:0<ε)(geo:Tendsto (fun n=>(d n:ℝ)/M n) atTop (𝓝 b)):
    ∃R:ℝ,0<R ∧ ∀n,(pairLaw (boltzTilt (M n) (p n)) (d n)).real
       ((event (d n))∩{v|R < |normalizedArea (M n) (d n) v|})≤ε*signPrice (p n) (d n):=by
  obtain ⟨R,rp,small⟩:=weak_laws_real_tight_box _ (conditional_area_clt M d p large bp geo) ep
  refine ⟨R,rp,?_⟩;intro n
  let Q:=pairLaw (boltzTilt (M n) (p n)) (d n)
  let A:=event (d n)
  let F:=normalizedArea (M n) (d n)
  let S: Set ℝ:={x|R < |x|}
  have sm:MeasurableSet S:=measurableSet_lt measurable_const continuous_abs.measurable
  have aM:MeasurableSet A:=(Set.to_countable _).measurableSet
  have eq:(areaGivenCutsLaw (p n) (d n):Measure ℝ) S=ProbabilityTheory.cond Q A (F ⁻¹' S):=
    Measure.map_apply (measurable_of_countable F) sm
  have L:=congrArg ENNReal.toReal (cond_mul_eq_inter aM (F ⁻¹' S) Q)
  rw [←eq,ENNReal.toReal_mul] at L
  change _≤ε*Q.real A
  apply le_trans (b:=(areaGivenCutsLaw (p n) (d n):Measure ℝ).real S*Q.real A)
  · exact L.ge
  · exact mul_le_mul_of_nonneg_right (small n) measureReal_nonneg
#print axioms actual_area_relative_tail
end KiwiLean.R007.BlockFourier.Temperature
