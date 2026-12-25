import KiwiLean.R404.Dec25CorridorCoupledPrice

/-! Simultaneous one-sided finite geometry tests. Hard and easy events can
be different and need not themselves have limiting probabilities. Only
the elementary errors against a finite list of ordinary common-coupling
observables and its ring bit are needed. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Set Filter
open scoped Topology Classical

theorem bounded_by_triangle {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    [IsFiniteMeasure μ] (A B C:Set Ω) : μ.real (A  \  C) ≤ μ.real (A  \  B) + μ.real (errors B C) := by
  refine (measureReal_mono (s₂:=(A  \  B)∪(errors B C)) ?_).trans (measureReal_union_le ..)
  rintro x ⟨a,c⟩
  by_cases b:x∈B
  · exact Or.inr (Or.inl ⟨b,c⟩)
  · exact Or.inl ⟨a,b⟩

theorem conditional_from_primitive_reads {Ω I:Type*}[MeasurableSpace Ω][Fintype I]
    (μ:Measure Ω)[IsFiniteMeasure μ] (H E C:ℕ→Set Ω) (Z:Set Ω)
    (Q:ℕ→I→Set Ω)(U:I→Set Ω)(accept:(I→Bool)→Prop)
    (q:∀i,Tendsto (fun n=>μ.real (errors (Q n i) (U i))) atTop (𝓝 0))
    (cond:Tendsto (fun n=>μ.real (errors (C n) Z)) atTop (𝓝 0))
    {c ε:ℝ} (cp:0<c)(ep:0<ε)(lo:∀ᶠ n in atTop,c≤μ.real (C n))(sub:∀n,E n⊆C n)
    (left:∀ᶠ n in atTop, μ.real (H n  \  {x|accept (fun i=> decide (x∈Q n i))}) ≤ ε*c/8)
    (right:∀ᶠ n in atTop, μ.real ({x|accept (fun i=>decide (x∈Q n i))}  \  E n) ≤ ε*c/8) :
    ∀ᶠ ij:ℕ×ℕ in atTop, μ.real (H ij.1)/μ.real (C ij.1)≤μ.real (E ij.2)/μ.real (C ij.2)+ε := by
  let T:= {x|accept (fun i=>decide (x∈U i))}
  let P:=fun n=>{x|accept (fun i=>decide (x∈Q n i))}
  have tie:= (finite_room_formula μ Q U q accept).eventually_lt_const
    (show (0:ℝ)<ε*c/8 by positivity)
  have condsmall:=cond.eventually_lt_const (show (0:ℝ)<ε*c/4 by positivity)
  apply conditional_two_mesh μ H E C T Z cp lo sub
  · filter_upwards [left,tie] with n a b
    have d:=bounded_by_triangle μ (H n) (P n) T
    change μ.real (H n  \  P n)≤_ at a
    change μ.real (errors (P n) T)<_ at b
    linarith only [a,b,d]
  · filter_upwards [right,tie] with n a b
    have part:T  \  E n ⊆ errors (P n) T ∪ (P n  \  E n):=by
      rintro x ⟨t,z⟩
      by_cases p:x∈P n
      · exact Or.inr ⟨p,z⟩
      · exact Or.inl (Or.inr ⟨t,p⟩)
    have d:=(measureReal_mono (μ:=μ) part).trans (measureReal_union_le ..)
    change μ.real (P n  \  E n) ≤ _ at a
    change μ.real (errors (P n) T)<_ at b
    linarith only [a,b,d]
  · exact condsmall.mono fun _ h=>h.le

#print axioms conditional_from_primitive_reads
end KiwiLean.R404.GPSRoom
end

