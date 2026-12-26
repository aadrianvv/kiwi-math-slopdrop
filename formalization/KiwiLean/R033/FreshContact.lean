import KiwiLean.P4a.IsonormalBand
import Mathlib.Analysis.SpecificLimits.Basic
/-! Atomless compact boundary for the fresh prefix law. A single
positive noise direction works simultaneously at all observation times,
for every deterministic continuous or merely measurable suffix shift.
This uses an actual isonormal process, not an atomless-minimum axiom. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal RealInnerProductSpace Topology
def touchesWall {ι W:Type*} (X:ι→W→ℝ) (g:ι→ℝ):Set W:=
  {w|(∀i,X i w≤g i) ∧ ∀n:ℕ,¬∀i,X i w≤g i-1/((n:ℝ)+1)}
theorem touchesWall_meas {ι W:Type*}[Countable ι][MeasurableSpace W]
    (X:ι→W→ℝ)(m:∀i,Measurable (X i))(g:ι→ℝ):MeasurableSet (touchesWall X g):=by
  have hm(h:ι→ℝ):MeasurableSet {w|∀i,X i w≤h i}:=by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i=>measurableSet_le (m i) measurable_const)
  apply (hm g).inter
  change MeasurableSet {w:W|∀n:ℕ,¬∀i:ι,X i w≤g i-1/((n:ℝ)+1)}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun n:ℕ=>(hm (fun i=>g i-1/((n:ℝ)+1))).compl)
theorem fresh_wall_null {ι E W:Type} [Countable ι] [MeasurableSpace W] {γ:Measure W}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J:E→ₗᵢ[ℝ]Lp ℝ 2 γ}
    (gauss:∀x,HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) γ)
    (u:ι→E){b:E}(unit:⟪b,b⟫=1){κ:ℝ}(kp:0<κ)(dir:∀i,κ≤⟪u i,b⟫)(g:ι→ℝ):
    γ (touchesWall (fun i=>⇑(J (u i))) g)=0:=by
  let _:= (gauss b).hasGaussianLaw.isProbabilityMeasure
  let D:=touchesWall (fun i=>⇑(J (u i))) g
  have B(n:ℕ):γ.real D≤(1/((n:ℝ)+1))/κ:=by
    let d:=1/((n:ℝ)+1)
    have d0:0≤d:=by dsimp only [d];positivity
    have H:=KiwiLean.P4a.Isonormal.level_band gauss u unit kp dir g (u:=-d) (v:=0) (by linarith)
    have incl:D⊆({w|∀i,J (u i) w≤g i+0}\{w|∀i,J (u i) w≤g i+ -d}):=by
      intro w hw
      refine ⟨fun i=>by simpa only [add_zero] using hw.1 i,?_⟩
      intro all
      exact hw.2 n (fun i=>by simpa only [sub_eq_add_neg,d] using all i)
    simpa only [zero_sub,neg_neg,d] using (measureReal_mono incl).trans H
  have lim:Tendsto (fun n:ℕ=>(1/((n:ℝ)+1))/κ) atTop (𝓝 0):=by
    simpa only [zero_div] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const κ
  exact (measureReal_eq_zero_iff).mp (le_antisymm (ge_of_tendsto' lim B) measureReal_nonneg)
#print axioms fresh_wall_null
end KiwiLean.R033
