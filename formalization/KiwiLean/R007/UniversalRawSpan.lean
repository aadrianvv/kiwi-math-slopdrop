import KiwiLean.R007.UniversalRawDecoder
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.SpecificLimits.Normed
/-! Closure of raw observables with one deterministic Borel decoder for an
arbitrary family of possibly different probability spaces and windows. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter
open scoped ENNReal Topology
variable {I X E:Type*} {Ω:I→Type*} [∀i,MeasurableSpace (Ω i)] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P:∀i,Measure (Ω i)}

def commonObservables (J:∀i,E →ₗᵢ[ℝ] Lp ℝ 2 (P i)) (r:∀i,Ω i→X):Submodule ℝ E where
  carrier:={v | ∃d:X→ℝ,Measurable d ∧ ∀i,∀ᵐw ∂P i,d (r i w)=J i v w}
  zero_mem':=by
    refine ⟨fun _=>0,measurable_const,fun i=>?_⟩
    rw [map_zero];exact (Lp.coeFn_zero ℝ 2 (P i)).symm
  add_mem':=by
    rintro u v ⟨f,mf,af⟩ ⟨g,mg,ag⟩
    refine ⟨fun z=>f z+g z,mf.add mg,fun i=>?_⟩
    rw [map_add];filter_upwards [af i,ag i,Lp.coeFn_add (J i u) (J i v)] with w a b c
    exact (congrArg₂ (·+·) a b).trans c.symm
  smul_mem':=by
    rintro c u ⟨f,mf,af⟩
    refine ⟨fun z=>c*f z,measurable_const.mul mf,fun i=>?_⟩
    rw [map_smul];filter_upwards [af i,Lp.coeFn_smul c (J i u)] with w a b
    exact (congrArg (c*·) a).trans b.symm

theorem common_observables_closed (J:∀i,E →ₗᵢ[ℝ] Lp ℝ 2 (P i)) (r:∀i,Ω i→X):
    IsClosed (commonObservables J r:Set E):=by
  apply IsSeqClosed.isClosed;intro u v hu hv
  choose d m h using (fun n=>show ∃d:X→ℝ,Measurable d ∧ ∀i,∀ᵐw ∂P i,d (r i w)=J i (u n) w from hu n)
  have pick(n:ℕ):∃k,‖u k-v‖≤(1/2:ℝ)^n:=by
    obtain ⟨k,hk⟩:=Metric.tendsto_atTop.1 hv ((1/2:ℝ)^n) (pow_pos (by norm_num) _)
    exact ⟨k,by simpa only [dist_eq_norm] using (hk k le_rfl).le⟩
  choose k hk using pick
  have sm:Summable (fun n=>‖u (k n)-v‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hk
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ)<1))
  refine ⟨universalRawDecoder (fun n=>d (k n)),universal_raw_decoder_meas (fun n=>m (k n)),fun i=>?_⟩
  exact universal_raw_decoder_ae (J i) (r i) (fun n=>d (k n)) v (fun n=>u (k n)) sm (fun n=>h (k n) i)

theorem read_closed_span_simultaneously (J:∀i,E →ₗᵢ[ℝ] Lp ℝ 2 (P i)) (r:∀i,Ω i→X)
    {S:Set E} (h:S⊆(commonObservables J r:Set E)) {v:E} (hv:v∈(Submodule.span ℝ S).topologicalClosure):
    ∃d:X→ℝ,Measurable d ∧ ∀i,∀ᵐw ∂P i,d (r i w)=J i v w:=
  (Submodule.span ℝ S).topologicalClosure_minimal (Submodule.span_le.mpr h) (common_observables_closed J r) hv
#print axioms common_observables_closed
#print axioms read_closed_span_simultaneously
end KiwiLean.R007.Gaussian
