import KiwiLean.R404.Dec25CorridorCauchyPanel
import KiwiLean.R404.Dec25CorridorCoupledPrice

/-! No limiting event, measurable selector, or continuum conditional law
is needed. Positive mass and a two-mesh Cauchy bound for the actual
denominator suffice, along with ordinary coupled Boolean readouts.
Right and left tests may still have different thresholds. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Set Filter
open scoped Topology Classical

theorem conditional_from_cauchy_reads {Ω I:Type*}[MeasurableSpace Ω][Fintype I]
    (μ:Measure Ω)[IsFiniteMeasure μ](H E C:ℕ→Set Ω)
    (Q:I→ℕ→Set Ω)(accept:(I→Bool)→Prop)
    (test:∀i,eventCauchy μ (Q i))(cond:eventCauchy μ C)
    {c ε:ℝ}(cp:0<c)(ep:0<ε)(floor:∀ᶠ n in atTop,c≤μ.real (C n))
    (inside:∀n,E n⊆C n)
    (left:∀ᶠ n in atTop,μ.real (H n \ {x|accept (fun i=>decide (x∈Q i n))})≤ε*c/4)
    (right:∀ᶠ n in atTop,μ.real ({x|accept (fun i=>decide (x∈Q i n))} \ E n)≤ε*c/4):
    ∀ᶠ ij:ℕ×ℕ in atTop, μ.real (H ij.1)/μ.real (C ij.1)≤μ.real (E ij.2)/μ.real (C ij.2)+ε:=by
  let T:=fun n=>{x|accept (fun i=>decide (x∈Q i n))}
  have ok:eventCauchy μ T:=eventCauchy_formula μ Q test accept
  have pos:0<ε*c/4:=by positivity
  have lf:Tendsto (Prod.fst:ℕ×ℕ→ℕ) atTop atTop:=tendsto_atTop.2 fun k=>eventually_atTop.2 ⟨(k,k),fun _ h=>h.1⟩
  have rt:Tendsto (Prod.snd:ℕ×ℕ→ℕ) atTop atTop:=tendsto_atTop.2 fun k=>eventually_atTop.2 ⟨(k,k),fun _ h=>h.2⟩
  filter_upwards [lf.eventually left,rt.eventually right,
    lf.eventually floor,rt.eventually floor,ok _ pos,cond _ pos] with ij h e n m t d
  let i:=ij.1
  let j:=ij.2
  have miss:μ.real (T i \ E j) ≤ μ.real (errors (T i) (T j))+μ.real (T j \ E j):=by
    apply (measureReal_mono (μ:=μ) (s₂:=errors (T i) (T j)∪(T j \ E j)) ?_ (measure_ne_top _ _)).trans (measureReal_union_le ..)
    rintro x ⟨hit,no⟩
    by_cases eq:x∈T j
    · exact .inr ⟨eq,no⟩
    exact .inl (.inl ⟨hit,eq⟩)
  have den:μ.real (C j \ C i)≤μ.real (errors (C i) (C j)):=
    measureReal_mono (μ:=μ) (s₂:=errors (C i) (C j)) (fun _ x=>Or.inr x) (measure_ne_top _ _)
  have ratio:=ratio_from_misses μ (H i) (E j) (C i) (C j) (T i) (C i) cp n (cp.trans_le m) (inside j)
  rw [Set.sdiff_self,measureReal_empty,add_zero] at ratio
  change μ.real (H i \ T i)≤_ at h
  change μ.real (T j \ E j)≤_ at e
  have cnt:μ.real (H i \ T i)+μ.real (T i \ E j)+μ.real (C j \ C i)≤ε*c:=by
    linarith only [h,e,t,d,miss,den]
  exact ratio.trans (add_le_add le_rfl ((div_le_iff₀ cp).mpr cnt))

#print axioms conditional_from_cauchy_reads
end KiwiLean.R404.GPSRoom
end

