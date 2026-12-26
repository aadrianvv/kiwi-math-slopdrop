import KiwiLean.R007.RawBorelDecoder
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Algebra.Module.Basic
/-! The loads that can be read from a fixed real process form a closed
linear subspace. This closes the Borel decoding argument after a deterministic
L² approximation; it does not assume that the observations are independent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Filter
open scoped ENNReal Topology
variable {Ω X E:Type*} [MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P:Measure Ω}

def observedLoads (J:E →ₗᵢ[ℝ] Lp ℝ 2 P) (r:Ω→X):Submodule ℝ E where
  carrier:={v | ∃d:X→ℝ,Measurable d ∧ ∀ᵐw ∂P,d (r w)=J v w}
  zero_mem':=by
    refine ⟨fun _=>0,measurable_const,?_⟩
    rw [map_zero];exact (Lp.coeFn_zero ℝ 2 P).symm
  add_mem':=by
    rintro u v ⟨a,ma,ha⟩ ⟨b,mb,hb⟩
    refine ⟨fun x=>a x+b x,ma.add mb,?_⟩
    rw [map_add];filter_upwards [ha,hb,Lp.coeFn_add (J u) (J v)] with w h k l
    exact (congrArg₂ (·+·) h k).trans l.symm
  smul_mem':=by
    rintro c u ⟨a,ma,ha⟩
    refine ⟨fun x=>c*a x,measurable_const.mul ma,?_⟩
    rw [map_smul];filter_upwards [ha,Lp.coeFn_smul c (J u)] with w h l
    exact (congrArg (c*·) h).trans l.symm

theorem observed_loads_closed (J:E →ₗᵢ[ℝ] Lp ℝ 2 P) (r:Ω→X):IsClosed (observedLoads J r:Set E):=by
  apply IsSeqClosed.isClosed
  intro u v hu hv
  choose d m h using (fun n=>show ∃d:X→ℝ,Measurable d ∧ ∀ᵐw ∂P,d (r w)=J (u n) w from hu n)
  exact raw_borel_decoder r d m h (J.continuous.continuousAt.tendsto.comp hv)

theorem read_closed_span (J:E →ₗᵢ[ℝ] Lp ℝ 2 P) (r:Ω→X) {S:Set E}
    (read:S⊆(observedLoads J r:Set E)) {v:E} (hv:v∈(Submodule.span ℝ S).topologicalClosure):
    ∃ d:X→ℝ,Measurable d ∧ ∀ᵐw ∂P,d (r w)=J v w :=
  (Submodule.span ℝ S).topologicalClosure_minimal (Submodule.span_le.mpr read) (observed_loads_closed J r) hv
#print axioms observed_loads_closed
#print axioms read_closed_span
end KiwiLean.R007.Gaussian
