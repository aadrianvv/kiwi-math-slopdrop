import KiwiLean.R404.Dec25CorridorAnnularMass
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Marginal estimates for reads all made on a single coupling imply the
probability limit of every finite Boolean combination in the original
experiment. No independence between queries, samples at different meshes,
or limiting indicators is assumed. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Set Filter
open scoped Topology Classical

theorem finite_prices_from_common_coupling {Ω Ξ I:Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype I]
    (μ:Measure Ω) [IsFiniteMeasure μ] (ν:Measure Ξ)
    (F:ℕ→Ω→Ξ) (mp:∀n,MeasurePreserving (F n) μ ν)
    (E:I→ℕ→Set Ξ) (meas:∀ i n,MeasurableSet (E i n))
    (reads:∀i,eventCauchy μ (fun n=>F n ⁻¹' E i n))
    (accept:(I→Bool)→Prop):
    ∃p:ℝ,Tendsto (fun n=>ν.real {x|accept (fun i=>decide (x∈E i n))}) atTop (𝓝 p):=by
  obtain ⟨p,hp⟩:=eventCauchy_has_mass μ
    (eventCauchy_formula μ (fun i n=>F n ⁻¹' E i n) reads accept)
  refine ⟨p,hp.congr fun n=>?_⟩
  let tests : Ξ→I→Bool:=fun x i=>decide (x∈E i n)
  have mt:Measurable tests:=by
    apply Measurable.of_eval
    intro i
    have eq:(fun x:Ξ=>tests x i)=(fun x=>if x∈E i n then true else false):=by
      funext x;by_cases hx:x∈E i n <;> simp [tests,hx]
    rw [eq]
    exact Measurable.ite (meas i n) measurable_const measurable_const
  have ma:MeasurableSet {v:I→Bool|accept v} := (Set.to_countable _).measurableSet
  exact (mp n).measureReal_preimage (ma.preimage mt).nullMeasurableSet

#print axioms finite_prices_from_common_coupling
end KiwiLean.R404.GPSRoom
end
