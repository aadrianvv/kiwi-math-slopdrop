import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
/-! Identifying nearcritical clocks from ONE honest crossing statistic,
not from any prior conclusion about full signed fields. This is a
convergence-of-types argument at one noncentral quantile. -/
noncomputable section
namespace KiwiLean.R404.ThresholdClock
open Filter Set Real
open scoped Topology
theorem ratio_from_quantile {ι:Type*}{l:Filter ι}
    (P:ι→ℝ→ℝ)(mono:∀i,Monotone (P i))(up step:ι→ℝ)(positive:∀ᶠ i in l,0<step i)
    (F:ℝ→ℝ)(strict:StrictMono F)(x:ℝ)
    (cdf:∀t:ℝ,Tendsto (fun i=>P i (t*step i)) l (𝓝 (F t)))
    (anchor:Tendsto (fun i=>P i (up i)) l (𝓝 (F x))):
    Tendsto (fun i=>up i/step i) l (𝓝 x):=by
  apply tendsto_order.mpr
  constructor
  · intro y low
    filter_upwards [positive,(cdf y).eventually_lt anchor (strict low)] with i pos h
    exact (lt_div_iff₀ pos).mpr (lt_of_not_ge (fun rev=>h.not_ge (mono i rev)))
  · intro y high
    filter_upwards [positive,anchor.eventually_lt (cdf y) (strict high)] with i pos h
    exact (div_lt_iff₀ pos).mpr (lt_of_not_ge (fun rev=>h.not_ge (mono i rev)))

theorem identify_clocks {ι:Type*}{l:Filter ι}[l.NeBot]
    (P:ι→ℝ→ℝ)(mono:∀i,Monotone (P i))(u v:ι→ℝ)(pos:∀ᶠ i in l,0<v i)
    (F G:ℝ→ℝ)(sf:StrictMono F)(sg:StrictMono G)(cg:Continuous G)
    (tail:Tendsto G atTop (𝓝 1))(below:F 1<1)
    (disk:∀t:ℝ,Tendsto (fun i=>P i (t*u i)) l (𝓝 (F t)))
    (other:∀t:ℝ,Tendsto (fun i=>P i (t*v i)) l (𝓝 (G t))):
    ∃a:ℝ,0<a ∧ G a=F 1 ∧ Tendsto (fun i=>u i/v i) l (𝓝 a):=by
  have zero:F 0=G 0:=tendsto_nhds_unique (by simpa only [zero_mul] using disk 0)
    (by simpa only [zero_mul] using other 0)
  have lower:G 0<F 1:=zero ▸ sf zero_lt_one
  obtain ⟨b,bp,hi⟩:=((eventually_gt_atTop (0:ℝ)).and (tail.eventually (eventually_gt_nhds below))).exists
  obtain ⟨a,ha,va⟩:=intermediate_value_Icc bp.le cg.continuousOn ⟨lower.le,hi.le⟩
  have ap:0<a:=sg.lt_iff_lt.mp (va ▸ lower)
  refine ⟨a,ap,va,ratio_from_quantile P mono u v pos G sg a other ?_⟩
  simpa only [one_mul,va] using disk 1
#print axioms ratio_from_quantile
#print axioms identify_clocks
end KiwiLean.R404.ThresholdClock