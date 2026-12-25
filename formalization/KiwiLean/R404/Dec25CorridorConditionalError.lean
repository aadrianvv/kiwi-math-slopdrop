import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Replacing an unconditioned event inside a conditional probability costs
the *unconditioned* exceptional mass divided by the actual conditioning
mass, never just the exceptional mass itself. No independence is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory

theorem conditional_replacement {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    {A E F B:Set Ω}(pos:0<μ.real A)(good:∀u∈A,u∉B→(u∈E↔u∈F)):
    |μ.real (A∩E)/μ.real A-μ.real (A∩F)/μ.real A|≤μ.real B/μ.real A:=by
  have cmp (X Y:Set Ω)(ok:∀u∈A,u∉B→u∈X→u∈Y):
      μ.real (A∩X)≤μ.real (A∩Y)+μ.real B:=by
    apply (measureReal_mono (s₂:=(A∩Y)∪B) ?_).trans (measureReal_union_le ..)
    rintro u ⟨a,x⟩
    by_cases b:u∈B
    · exact Or.inr b
    · exact Or.inl ⟨a,ok u a b x⟩
  rw [←sub_div,abs_div,abs_of_pos pos]
  apply div_le_div_of_nonneg_right _ pos.le
  exact abs_sub_le_iff.mpr ⟨by linarith only [cmp E F (fun u a b=>(good u a b).mp)],
    by linarith only [cmp F E (fun u a b=>(good u a b).mpr)]⟩

#print axioms conditional_replacement
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end

