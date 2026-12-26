import KiwiLean.S0003.SmoothAvoidingCore
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Sequences
/-! Closure in the original L² space preserves the zero trace on every
point of an obstacle except a set of original volume zero. This uses the
definition by open-neighborhood vanishing and an actual a.e.-convergent
subsequence, not a boundary-regularity assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology

theorem closed_vanishing_set {X:Type*} [MeasurableSpace X] (ν:Measure X) (A:Set X):
    IsClosed {f:Lp ℝ 2 ν|∀ᵐx ∂ν,x∈A→f x=0}:=by
  apply IsSeqClosed.isClosed
  intro f z hf lim
  obtain ⟨φ,_,ae⟩:=(tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  have every:∀ᵐx ∂ν,∀n:ℕ,x∈A→f n x=0:=ae_all_iff.mpr hf
  filter_upwards [every,ae] with x zero conv
  intro hx
  have h:Tendsto (fun n=>f (φ n) x) atTop (𝓝 0):=
    tendsto_const_nhds.congr (fun n=>(zero (φ n) hx).symm)
  exact tendsto_nhds_unique conv h

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] (I:ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [MeasurableSpace M] [RiemannianBundle (fun (x:M)=>TangentSpace I x)]

theorem true_killed_ae_trace (ν:Measure M) [IsFiniteMeasure ν] (A:Set M)
    {z:Lp ℝ 2 ν × ℝ} (hz:z∈closure (smoothAvoidingEpigraph I ν A)):
    ∀ᵐx ∂ν,x∈A→z.1 x=0:=by
  apply closure_minimal (s:=smoothAvoidingEpigraph I ν A)
    (t:=Prod.fst ⁻¹' {f:Lp ℝ 2 ν|∀ᵐx ∂ν,x∈A→f x=0}) ?_
    ((closed_vanishing_set ν A).preimage continuous_fst) hz
  rintro w ⟨f,_,mf,_,_,_,wf,_,U,_,au,away⟩
  change ∀ᵐx ∂ν,x∈A→w.1 x=0
  rw [wf]
  filter_upwards [mf.coeFn_toLp] with x hx
  intro hA
  rw [hx]
  exact away (au hA)

theorem true_killed_constant_excluded (ν:Measure M) [IsFiniteMeasure ν] (A:Set M)
    (mass:0<ν A) (s:ℝ) : (Lp.const 2 ν (1:ℝ),s)∉closure (smoothAvoidingEpigraph I ν A):=by
  intro hz
  apply mass.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [true_killed_ae_trace I ν A hz,Lp.coeFn_const (μ:=ν) (p:=2) (c:=(1:ℝ))] with x van read
  intro hA
  have no:=van hA
  change Lp.const 2 ν (1:ℝ) x=0 at no
  rw [read] at no
  exact one_ne_zero no

#print axioms closed_vanishing_set
#print axioms true_killed_ae_trace
#print axioms true_killed_constant_excluded
end KiwiLean.S0003
