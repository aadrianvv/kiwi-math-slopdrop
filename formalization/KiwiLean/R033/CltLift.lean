import KiwiLean.R033.CltInput
import KiwiLean.R033.QuantileLaw
import KiwiLean.R007.PairedStatisticLift
/-! Lift the single shared quantile seed to actual iid vector-valued
coefficient blocks on both sides, with the original full product laws.
For every block length this realizes the scalar transport exactly. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal MeasureTheory
def groupSeed (ν:Measure ℝ) (n:ℕ):ℝ→ℝ:=quantVal (normalizedSum ν n)
theorem groupSeed_meas (ν:Measure ℝ) (n:ℕ):Measurable (groupSeed ν n):=quant_meas _
theorem actual_coupled_groups (ν ρ:Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (n:ℕ): ∃Q:Measure ((ℝ×(Fin n→ℝ))×(Fin n→ℝ)),IsProbabilityMeasure Q ∧
    MeasurePreserving (fun z:((ℝ×(Fin n→ℝ))×(Fin n→ℝ))=>z.1.1) Q quantUniform ∧
    MeasurePreserving (fun z:((ℝ×(Fin n→ℝ))×(Fin n→ℝ))=>z.1.2) Q (Measure.pi fun _:Fin n=>ν) ∧
    MeasurePreserving Prod.snd Q (Measure.pi fun _:Fin n=>ρ) ∧
    (∀ᵐ z ∂Q,groupStatistic n z.1.2=groupSeed ν n z.1.1 ∧ groupStatistic n z.2=groupSeed ρ n z.1.1) ∧
    (∫z,(groupStatistic n z.1.2-groupStatistic n z.2)^2 ∂Q)=
      ∫u,(groupSeed ν n u-groupSeed ρ n u)^2 ∂quantUniform:=by
  let V:=Measure.pi fun _:Fin n=>ν
  let W:=Measure.pi fun _:Fin n=>ρ
  have P(ζ:Measure ℝ) [IsProbabilityMeasure ζ]:
      quantUniform.map (groupSeed ζ n) = (Measure.pi fun _:Fin n=>ζ).map (groupStatistic n):=
    (quantile_law (normalizedSum ζ n)).map_eq.trans (coordinate_group_law ζ n).map_eq.symm
  obtain ⟨Q,hQ,eQ,pQ,qQ,J⟩:=KiwiLean.R007.BlockFourier.lift_both_real_statistics quantUniform V W
    (groupSeed ν n) (groupSeed ρ n) (groupStatistic n) (groupStatistic n)
    (groupSeed_meas _ _) (groupSeed_meas _ _) (groupStatistic_meas _) (groupStatistic_meas _) (P ν) (P ρ)
  refine ⟨Q,hQ,eQ,pQ,qQ,J,?_⟩
  let g:=fun u:ℝ=>(groupSeed ν n u-groupSeed ρ n u)^2
  have mg:Measurable g:=((groupSeed_meas _ _).sub (groupSeed_meas _ _)).pow_const _
  calc
    _ = ∫z,g z.1.1 ∂Q:=by apply integral_congr_ae;filter_upwards [J] with z h;rw [h.1,h.2]
    _ = ∫u,g u ∂quantUniform:=by
      have m:=integral_map eQ.measurable.aemeasurable (μ:=Q) (f:=g) mg.aestronglyMeasurable
      rw [eQ.map_eq] at m
      exact m.symm
#print axioms actual_coupled_groups
end KiwiLean.R033
