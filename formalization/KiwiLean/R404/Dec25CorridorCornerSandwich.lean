import KiwiLean.R404.Dec25CorridorCauchyPanel

/-! Squeezing a discrete annular event need not hold configuration by
configuration at four microscopic corner contacts. A single exceptional
set of vanishing original (not conditional) mass is enough. We compare
the observation on the original common coupling, so conjunctions with
arbitrary other sample-dependent tests are preserved. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Set Filter
open scoped Topology Classical

theorem corner_sandwich_bound {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    {L U A E:Set Ω}(ml:MeasurableSet L)(me:MeasurableSet E)(la:L⊆A∪E)(au:A⊆U∪E):
    μ.real (errors A L)≤ μ.real U-μ.real L+2*μ.real E:=by
  have inside:L\E⊆U∪E:=fun x h=>(la h.1).elim (fun ha=>au ha) (fun he=>False.elim (h.2 he))
  have control : errors A L⊆(U∪E)\(L\E):=by
    rintro x (⟨ha,nl⟩|⟨hl,na⟩)
    · exact ⟨au ha,fun h=>nl h.1⟩
    have e: x∈E:=(la hl).resolve_left na
    exact ⟨Or.inr e,fun h=>h.2 e⟩
  have ln:μ.real L≤μ.real (L\E)+μ.real E:=by
    apply (measureReal_mono (s₂:=(L\E)∪E) ?_).trans (measureReal_union_le ..)
    intro x h
    by_cases b:x∈E
    · exact Or.inr b
    exact Or.inl ⟨h,b⟩
  have h:=measureReal_mono (μ:=μ) control
  rw [measureReal_sdiff inside (ml.diff me)] at h
  linarith only [h,ln,measureReal_union_le (μ:=μ) U E]

theorem eventCauchy_from_arm_brackets {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (A:ℕ→Set Ω) (bounds:∀ε:ℝ,0<ε→∃(L U E:ℕ→Set Ω)(l u:ℝ),
       eventCauchy μ L ∧ u-l<ε ∧
       Tendsto (fun n=>μ.real (L n)) atTop (𝓝 l) ∧ Tendsto (fun n=>μ.real (U n)) atTop (𝓝 u) ∧
       ∀ᶠ n in atTop,MeasurableSet (L n) ∧ MeasurableSet (E n) ∧ μ.real (E n)≤ε ∧
         L n⊆A n∪E n ∧ A n⊆U n∪E n):eventCauchy μ A:=by
  apply eventCauchy_approx μ
  intro ε pos
  obtain ⟨L,U,E,l,u,good,gap,lo,hi,geom⟩:=bounds (ε/4) (by linarith)
  refine ⟨L,good,?_⟩
  filter_upwards [geom,(hi.sub lo).eventually_lt_const (show u-l<ε/3 by linarith)] with n facts price
  obtain ⟨ml,me,cost,left,right⟩:=facts
  have actual:=corner_sandwich_bound μ ml me left right
  change μ.real (U n)-μ.real (L n)<ε/3 at price
  linarith only [actual,price,cost,pos]

#print axioms corner_sandwich_bound
#print axioms eventCauchy_from_arm_brackets
end KiwiLean.R404.GPSRoom
end
