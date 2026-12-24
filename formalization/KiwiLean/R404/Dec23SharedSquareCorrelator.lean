import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
/-! Correct comparison of two one-arm normalization conventions by the
*identical measured two-point numerator*. No microscopic events are
identified. -/
noncomputable section
namespace KiwiLean.R404
open Filter Real
open scoped Topology

theorem scaling_from_shared_square_correlator {I:Type*}{l:Filter I}{f a b:I→ℝ}
    (na:∀i,0≤a i)(nb:∀i,0≤b i){P Q:ℝ}(p:0<P)(q:0<Q)
    (A:Tendsto (fun i=>f i/(a i)^2) l (𝓝 P))(B:Tendsto (fun i=>f i/(b i)^2) l (𝓝 Q)):
    Tendsto (fun i=>b i/a i) l (𝓝 (Real.sqrt (P/Q))):=by
  have E:Tendsto (fun i=>(b i/a i)^2) l (𝓝 (P/Q)):=by
    apply (A.div B q.ne').congr'
    filter_upwards [A.eventually (eventually_gt_nhds p),B.eventually (eventually_gt_nhds q)] with i ha hb
    have ap:a i≠0:=by intro z;rw [z,zero_pow (by decide),div_zero] at ha;exact ha.false
    have bp:b i≠0:=by intro z;rw [z,zero_pow (by decide),div_zero] at hb;exact hb.false
    have fp:f i≠0:=by intro z;rw [z,zero_div] at ha;exact ha.false
    change (f i/(a i)^2)/(f i/(b i)^2)=(b i/a i)^2
    field_simp [ap,bp,fp]
  have S:=(Real.continuous_sqrt.tendsto (P/Q)).comp E
  simpa only [Function.comp_def,Real.sqrt_sq (div_nonneg (nb _) (na _))] using S

#print axioms scaling_from_shared_square_correlator
end KiwiLean.R404
end
