import KiwiLean.R033.ConditionalStreamLaw
import KiwiLean.R033.SquareSetwise
/-! Finite tests, including the sign or exact zero of the end coefficient,
are genuinely continuous *in probability along the given measures*. Weak
convergence alone would not have justified discarding an atom at zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology

theorem setwise_physical_prefix {Y:Type*}[MeasurableSpace Y]
    (W:Measure Y)[IsProbabilityMeasure W](ν:Measure ℝ)[IsProbabilityMeasure ν]
    (X:Y→ℕ→ℝ)(raw:MeasurePreserving X W (Measure.infinitePi (fun _:ℕ=>ν)))
    (A:ℕ→Set Y)(ap:∀n,W (A n)≠0)(μ:ProbabilityMeasure (ℕ→ℝ))
    (lim:Tendsto (fun n=>conditionalStreamLaw W X (A n) (ap n)) atTop (𝓝 μ))
    (m:ℕ){C:ℝ}(cp:0<C)
    (price:∀E:Set (Fin m→ℝ),MeasurableSet E→∀ᶠ n:ℕ in atTop,
      (W.real (A n∩(fun y=>seqPrefix m (X y)) ⁻¹' E)/W.real (A n))^2≤C*W.real ((fun y=>seqPrefix m (X y)) ⁻¹' E))
    (E:Set (Fin m→ℝ))(me:MeasurableSet E):
    Tendsto (fun n=>W.real (A n∩(fun y=>seqPrefix m (X y)) ⁻¹' E)/W.real (A n)) atTop
      (𝓝 ((μ:Measure (ℕ→ℝ)).real (seqPrefix m ⁻¹' E))):=by
  let P:=fun n=>conditionalStreamLaw W X (A n) (ap n)
  have w:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ lim (seqPrefix_cont m)
  have t:=(seqPrefix_iid ν m).comp raw
  have h(B:Set (Fin m→ℝ))(mb:MeasurableSet B):∀ᶠ n in atTop,
      (((P n).map (seqPrefix m):Measure (Fin m→ℝ)).real B)^2≤C*(Measure.pi (fun _:Fin m=>ν)).real B:=by
    have eq:W.real ((fun y=>seqPrefix m (X y)) ⁻¹' B)=(Measure.pi (fun _:Fin m=>ν)).real B:=
      congrArg ENNReal.toReal (t.measure_preimage mb.nullMeasurableSet)
    filter_upwards [price B mb] with n pn
    change (((conditionalStreamLaw W X (A n) (ap n)).map (seqPrefix m):Measure (Fin m→ℝ)).real B)^2≤_
    rw [conditional_prefix_mass W X raw.measurable _ _ m B mb,←eq]
    exact pn
  have H:=setwise_from_square_price (Measure.pi (fun _:Fin m=>ν)) w cp h E me
  have mass:((μ.map (seqPrefix m):Measure (Fin m→ℝ)).real E)=(μ:Measure (ℕ→ℝ)).real (seqPrefix m ⁻¹' E):=
    congrArg ENNReal.toReal (μ.map_apply' (seqPrefix_cont m).measurable.aemeasurable me)
  rw [mass] at H
  exact H.congr (fun n=>conditional_prefix_mass W X raw.measurable _ _ m E me)

#print axioms setwise_physical_prefix
end KiwiLean.R033
