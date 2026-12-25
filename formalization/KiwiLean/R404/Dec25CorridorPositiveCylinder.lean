import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative transfer of a joint panel between two meshes.
All positive *joint* intersections are needed in general. Equal
one-coordinate crossing marginals do not justify the comparison. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory
open scoped Classical

def cylinder {X I:Type*}(E:I→Set X)(A B:Finset I):Set X:=
  {w|(∀ i∈A,w∈E i) ∧ ∀i∈B,w∉E i}

theorem split_cylinder {X I:Type*}[MeasurableSpace X] (μ:Measure X)[IsFiniteMeasure μ]
    [DecidableEq I](E:I→Set X){j:I}(m:MeasurableSet (E j))(A B:Finset I):
    μ.real (cylinder E A (insert j B))=μ.real (cylinder E A B)-μ.real (cylinder E (insert j A) B):=by
  have l:cylinder E (insert j A) B=cylinder E A B∩E j:=by
    ext x; simp only [cylinder,mem_ofPred_eq,Finset.forall_mem_insert,mem_inter_iff];tauto
  have r:cylinder E A (insert j B)=cylinder E A B\E j:=by
    ext x; simp only [cylinder,mem_ofPred_eq,Finset.forall_mem_insert,mem_sdiff];tauto
  have H:=measureReal_inter_add_sdiff (μ:=μ) (s:=cylinder E A B) m
  rw [←l,←r] at H
  linarith

theorem signed_cylinder_cost {X Y I:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)[IsFiniteMeasure μ](ν:Measure Y)[IsFiniteMeasure ν]
    (E:I→Set X)(F:I→Set Y)(em:∀i,MeasurableSet (E i))(fm:∀i,MeasurableSet (F i))
    {D:ℝ}(positive:∀A:Finset I,|μ.real (cylinder E A ∅)-ν.real (cylinder F A ∅)|≤D)
    (A B:Finset I):
    |μ.real (cylinder E A B)-ν.real (cylinder F A B)|≤2^B.card*D:=by
  classical
  induction B using Finset.induction_on generalizing A with
  | empty => simpa only [Finset.card_empty,pow_zero,one_mul] using positive A
  | @insert j B hj ih =>
    rw [split_cylinder μ E (em j),split_cylinder ν F (fm j),Finset.card_insert_of_notMem hj,pow_succ]
    rw [show μ.real (cylinder E A B)-μ.real (cylinder E (insert j A) B)-
             (ν.real (cylinder F A B)-ν.real (cylinder F (insert j A) B)) =
             (μ.real (cylinder E A B)-ν.real (cylinder F A B)) -
             (μ.real (cylinder E (insert j A) B)-ν.real (cylinder F (insert j A) B)) by ring]
    exact (abs_sub ..).trans ((add_le_add (ih A) (ih (insert j A))).trans (by ring_nf;exact le_rfl))

#print axioms signed_cylinder_cost
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end
