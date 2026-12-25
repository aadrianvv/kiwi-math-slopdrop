import KiwiLean.R033.ConditionalStreamLaw
import KiwiLean.R033.WeakSquareProbability
/-! Any weak limit of the actual conditioned coefficient streams inherits
the uniform finite-cylinder pricing, even on Borel sets whose boundaries
carry ordinary positive mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology

theorem weak_prefix_price {Y:Type*}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (ν:Measure ℝ)[IsProbabilityMeasure ν](X:Y→ℕ→ℝ)
    (raw:MeasurePreserving X W (Measure.infinitePi (fun _:ℕ=>ν)))
    (A:ℕ→Set Y)(ap:∀n,W (A n)≠0)(μ:ProbabilityMeasure (ℕ→ℝ))
    (lim:Tendsto (fun n=>conditionalStreamLaw W X (A n) (ap n)) atTop (𝓝 μ))
    (m:ℕ){C:ℝ}(cp:0<C)
    (pre:∀E:Set (Fin m→ℝ),IsOpen E→∀ᶠ n:ℕ in atTop,
      (W.real (A n∩(fun y=>seqPrefix m (X y)) ⁻¹' E)/W.real (A n))^2≤C*W.real ((fun y=>seqPrefix m (X y)) ⁻¹' E))
    (E:Set (Fin m→ℝ))(me:MeasurableSet E):
    ((μ:Measure (ℕ→ℝ)).real (seqPrefix m ⁻¹' E))^2≤C*(Measure.pi (fun _:Fin m=>ν)).real E:=by
  let P:=fun n=>conditionalStreamLaw W X (A n) (ap n)
  have pr:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ lim (seqPrefix_cont m)
  have t:= (seqPrefix_iid ν m).comp raw
  have orig (B:Set (Fin m→ℝ))(mb:MeasurableSet B):
       W.real ((fun y=>seqPrefix m (X y)) ⁻¹' B)=(Measure.pi (fun _:Fin m=>ν)).real B:=
      congrArg ENNReal.toReal (t.measure_preimage mb.nullMeasurableSet)
  have d:∀G:Set (Fin m→ℝ),IsOpen G→∀ᶠ n:ℕ in atTop,
    (((P n).map (seqPrefix m):Measure (Fin m→ℝ)).real G)^2≤C*(Measure.pi (fun _:Fin m=>ν)).real G:=by
    intro G op;filter_upwards [pre G op] with n hn
    rw [←orig G op.measurableSet];change (((conditionalStreamLaw W X (A n) (ap n)).map (seqPrefix m) :Measure (Fin m→ℝ)).real G)^2≤_
    rw [conditional_prefix_mass W X raw.measurable _ _ m G op.measurableSet]
    exact hn
  have p:=weak_square_probability (Measure.pi (fun _:Fin m=>ν)) pr cp d E
  have e:((μ.map (seqPrefix m):Measure (Fin m→ℝ)).real E)=(μ:Measure (ℕ→ℝ)).real (seqPrefix m ⁻¹' E):=
    congrArg ENNReal.toReal (μ.map_apply' (seqPrefix_cont m).measurable.aemeasurable me)
  rwa [e] at p
#print axioms weak_prefix_price
end KiwiLean.R033
