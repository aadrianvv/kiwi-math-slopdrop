import KiwiLean.R404.Dec25CorridorCauchyPanel

/-! Convergence of numerical arm probabilities does not have to be
postulated in addition to the published convergence of fixed arm
indicators on a common sample. No measurability of the limiting event,
or even choice of a particular such event, is used. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Set Filter
open scoped Topology

theorem dist_mass_le_errors {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ](A B:Set Ω):
    dist (μ.real A) (μ.real B) ≤ μ.real (errors A B) :=by
  have first:μ.real A≤μ.real B+μ.real (errors A B):=by
    apply (measureReal_mono (s₂:=B∪errors A B) ?_).trans (measureReal_union_le ..)
    intro x h
    by_cases bx:x∈B
    · exact .inl bx
    exact .inr (.inl ⟨h,bx⟩)
  have last:μ.real B≤μ.real A+μ.real (errors A B):=by
    apply (measureReal_mono (s₂:=A∪errors A B) ?_).trans (measureReal_union_le ..)
    intro x h
    by_cases bx:x∈A
    · exact .inl bx
    exact .inr (.inr ⟨h,bx⟩)
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith only [last],by linarith only [first]⟩

theorem eventCauchy_has_mass {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    {E:ℕ→Set Ω}(c:eventCauchy μ E):
    ∃p:ℝ,Tendsto (fun n=>μ.real (E n)) atTop (𝓝 p):=by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  obtain ⟨N,hN⟩:=eventually_atTop.mp (c (ε/2) (half_pos ep))
  refine ⟨max N.1 N.2,fun m hm n hn=>?_⟩
  have h:=hN (m,n) (show N≤(m,n) from ⟨(le_max_left ..).trans hm,(le_max_right ..).trans hn⟩)
  exact (dist_mass_le_errors μ (E m) (E n)).trans_lt (h.trans_lt (half_lt_self ep))

#print axioms eventCauchy_has_mass
end KiwiLean.R404.GPSRoom
end
