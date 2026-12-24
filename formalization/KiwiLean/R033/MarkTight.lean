import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecificLimits.Basic
/-! Compactness for entire jointly marked endpoint-noise histories. Each
coordinate may be dominated by a different ordinary finite path law; no
uniformity in the coordinate, independence, or tightness of a full
unconditioned infinite-product law is assumed. The second version needs
only a squared comparison of event masses, as obtained by resampling. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology
theorem tight_of_block_compacts {ι X:Type*} [Countable ι] [TopologicalSpace X] [MeasurableSpace X]
    (S:Set (Measure (ι→X)))
    (tight:∀i:ι,∀δ:ℝ≥0,0<δ→∃K:Set X,IsCompact K ∧
       ∀μ∈S,μ ((fun z:ι→X=>z i) ⁻¹' Kᶜ)≤(δ:ℝ≥0∞)):
    IsTightMeasureSet S:=by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε pos
  obtain ⟨δ,p,sum⟩:=ENNReal.exists_pos_sum_of_countable pos.ne' ι
  choose K c small using fun i=>tight i (δ i) (p i)
  refine ⟨univ.pi K,isCompact_univ_pi c,?_⟩
  intro μ h
  have E:(univ.pi K)ᶜ ⊆ ⋃i,(fun z:ι→X=>z i) ⁻¹' (K i)ᶜ:=by
    intro x hx
    by_contra hn
    exact hx (fun i _=>by by_contra! h; exact hn (mem_iUnion.mpr ⟨i,h⟩))
  exact (measure_mono E).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (fun i=>small i μ h)).trans sum.le))

theorem compact_of_dominated_block_laws {ι X:Type*} [Countable ι] [TopologicalSpace X]
    [T2Space X] [IsCompletelyPseudoMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (S:Set (ProbabilityMeasure (ι→X)))(R:ι→Measure X)[∀i,IsFiniteMeasure (R i)]
    (dom:∀μ∈S,∀i,(μ:Measure (ι→X)).map (fun z=>z i) ≤R i):
    IsCompact (closure S):=by
  apply isCompact_closure_of_isTightMeasureSet
  apply tight_of_block_compacts
  intro i δ d
  obtain ⟨K,c,b⟩:=isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ:=R i)) (δ:ℝ≥0∞) (ENNReal.coe_pos.mpr d)
  refine ⟨K,c,?_⟩
  rintro _ ⟨μ,h,rfl⟩
  rw [←Measure.map_apply (measurable_pi_apply i) c.isClosed.measurableSet.compl]
  exact ((dom μ h i) _).trans (b (R i) (mem_singleton _))

theorem compact_of_block_event_squares {ι X:Type*} [Countable ι] [TopologicalSpace X]
    [T2Space X] [IsCompletelyPseudoMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (S:Set (ProbabilityMeasure (ι→X)))(P:ι→Measure X)[∀i,IsProbabilityMeasure (P i)]
    (C:ι→ℝ) (c0:∀i,0≤C i)
    (price:∀μ∈S,∀i,∀U:Set X,MeasurableSet U→
      ((μ:Measure (ι→X)).real ((fun z=>z i) ⁻¹' U))^2≤C i*(P i).real U):
    IsCompact (closure S):=by
  apply isCompact_closure_of_isTightMeasureSet
  apply tight_of_block_compacts
  intro i δ d
  let b:ℝ:=(δ:ℝ)^2/(1+C i)
  have cp:0<1+C i:=by linarith only [c0 i]
  have dp:0<(δ:ℝ):=by exact_mod_cast d
  have bd:0<b:=div_pos (pow_pos dp 2) cp
  obtain ⟨K,c,small⟩:=isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ:=P i)) (ENNReal.ofReal b) (ENNReal.ofReal_pos.mpr bd)
  have hK:(P i).real Kᶜ≤b:=by
    simpa only [Measure.real,ENNReal.toReal_ofReal bd.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (small (P i) (mem_singleton _))
  refine ⟨K,c,?_⟩
  rintro _ ⟨μ,h,rfl⟩
  let U:=(fun z:ι→X=>z i) ⁻¹' Kᶜ
  have A:((μ:Measure (ι→X)).real U)^2≤C i*b:=(price μ h i _ c.isClosed.measurableSet.compl).trans
    (mul_le_mul_of_nonneg_left hK (c0 i))
  have eq:(1+C i)*b=(δ:ℝ)^2:=by dsimp only [b];field_simp [cp.ne']
  have small':(μ:Measure (ι→X)).real U≤(δ:ℝ):=by nlinarith [NNReal.coe_nonneg δ]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp small'
#print axioms compact_of_dominated_block_laws
#print axioms compact_of_block_event_squares
end KiwiLean.R033
