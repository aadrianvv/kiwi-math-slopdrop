import KiwiLean.R033.PhysicalRightLaw
import KiwiLean.R033.UnitRightFloor
/-! The unconditioned floor for a *single* actual cropped Kac end, with
both the direct and reflected read on the very same completed iid-coupled
white-noise blocks. The price is uniform in the degree and in any
countable set of test frequencies in a fixed compact interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology ProbabilityTheory
theorem actual_right_floor (F:FBM.{0} (1/2)){K C:ℝ}(k0:0≤K)(c0:0≤C):
  ∃p:ℝ,0<p ∧ p≤1 ∧ ∀{Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (H:ℕ),2≤H→∀(e:ℕ→Y→F.Ω),iIndepFun e W→(∀i,MeasurePreserving (e i) W F.μ)→
    ∀J:ℝ,1≤J/((H:ℝ)+2)→J/((H:ℝ)+2)≤3→
    ∀{ι:Type}[Countable ι](v:ι→Bool×ℝ),(∀i,(v i).2∈Icc 0 K)→
    let R:ℝ:=(H:ℝ)+2
    p≤W.real {z|∀i,(sqrt R)⁻¹ * smoothActualRead F H e (rightLoad (v i).1 (v i).2 R J) z ≤ -C}:=by
  obtain ⟨p,pp,p1,U⟩:=unit_right_floor F k0 c0
  refine ⟨p,pp,p1,?_⟩
  intro Y my W wp H h e ind law J j1 j3 ι _ v loc
  let R:ℝ:=(H:ℝ)+2
  have r0:0<R:=by dsimp only [R];positivity
  have r4:4≤R:=by dsimp only [R];exact_mod_cast (show 4≤H+2 by omega)
  let a:=2/R
  have a0:0≤a:=div_nonneg (by norm_num) r0.le
  have a2:a≤1/2:=(div_le_iff₀ r0).mpr (by linarith only [r4])
  have ab:a<1:=by linarith only [a2]
  exact (U a0 a2 j1 j3 v loc).trans_eq (actual_right_law F W H e ind law J v (fun _=>-C) ab).symm
#print axioms actual_right_floor
end KiwiLean.R033
