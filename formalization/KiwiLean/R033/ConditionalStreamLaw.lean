import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
/-! Genuine conditioned law of the whole infinite coefficient stream.
Restricting to any finite cylinder gives exactly its normalized original
joint mass. Neither independence after conditioning nor boundary continuity
is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology

def seqPrefix (m:ℕ)(v:ℕ→ℝ)(j:Fin m):ℝ:=v j.val

theorem seqPrefix_cont (m:ℕ):Continuous (seqPrefix m):=continuous_pi (fun i=>continuous_apply i.val)

theorem seqPrefix_iid (ν:Measure ℝ)[IsProbabilityMeasure ν](m:ℕ):
    MeasurePreserving (seqPrefix m) (Measure.infinitePi (fun _:ℕ=>ν)) (Measure.pi (fun _:Fin m=>ν)):=by
  let V:=Measure.infinitePi (fun _:ℕ=>ν)
  have ind:iIndepFun (fun (j:ℕ)(ω:ℕ→ℝ)=>ω j) V:=iIndepFun_infinitePi (X:=fun _ x=>x) (fun _=>measurable_id)
  have joint:=(ind.precomp (g:=fun j:Fin m=>j.val) Fin.val_injective).hasLaw_pi
    (fun (i:Fin m)=>(measurePreserving_eval_infinitePi (fun _:ℕ=>ν) i.val).hasLaw)
  exact ⟨(seqPrefix_cont m).measurable,joint.map_eq⟩

def conditionalStreamLaw {Y:Type*}[MeasurableSpace Y](W:Measure Y)[IsFiniteMeasure W]
    (X:Y→ℕ→ℝ)(A:Set Y)(pos:W A≠0):ProbabilityMeasure (ℕ→ℝ):=
  letI :IsProbabilityMeasure (ProbabilityTheory.cond W A):=cond_isProbabilityMeasure pos
  (ProbabilityTheory.cond W A).toProbabilityMeasure.map X

theorem conditional_prefix_mass {Y:Type*}[MeasurableSpace Y](W:Measure Y)[IsFiniteMeasure W]
    (X:Y→ℕ→ℝ)(mx:Measurable X)(A:Set Y)(ap:W A≠0)(m:ℕ)(E:Set (Fin m→ℝ))(me:MeasurableSet E):
    (((conditionalStreamLaw W X A ap).map (seqPrefix m):Measure (Fin m→ℝ)).real E)=
      W.real (A∩(fun y=>seqPrefix m (X y)) ⁻¹' E)/W.real A:=by
  have pm:MeasurableSet (seqPrefix m ⁻¹' E):=(seqPrefix_cont m).measurable me
  have pm':MeasurableSet (X ⁻¹' (seqPrefix m ⁻¹' E)):=mx pm
  change (((ProbabilityTheory.cond W A).map X).map (seqPrefix m) E).toReal=_
  rw [Measure.map_apply (seqPrefix_cont m).measurable me,Measure.map_apply mx pm,cond_apply' pm' W]
  simp only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
  exact mul_comm ..
#print axioms seqPrefix_iid
#print axioms conditional_prefix_mass
end KiwiLean.R033
