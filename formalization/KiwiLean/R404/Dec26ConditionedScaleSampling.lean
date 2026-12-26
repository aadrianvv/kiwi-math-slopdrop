import KiwiLean.R404.Dec26FiniteCriticalJointPrices
import KiwiLean.R404.Dec26RegularMeshScale
import KiwiLean.R404.Dec26DilatedIntegerMesh

/-! A same-field ratio can be read on one good dilation that hits every
integer. The denominator is a real probability, and there is no
independence or separately imposed joint convergence. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set MeasureTheory Filter KiwiLean.R404.GPSRoom
open scoped Topology Classical

private theorem meet_events_cauchy {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    {A B:ℕ→Set Ω}(a:eventCauchy μ A)(b:eventCauchy μ B):eventCauchy μ (fun n=>A n∩B n):=by
  intro ε pos
  filter_upwards [a _ (half_pos pos),b _ (half_pos pos)] with p l r
  have sub:errors (A p.1∩B p.1) (A p.2∩B p.2)⊆errors (A p.1) (A p.2)∪errors (B p.1) (B p.2):=by
    intro x h
    simp only [errors,Set.mem_union,Set.mem_sdiff,mem_inter_iff] at h ⊢
    tauto
  exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans ((add_le_add l r).trans_eq (add_halves ε)))

theorem conditioned_prices_from_one_scale {Ω Ξ:Type*}[MeasurableSpace Ω][MeasurableSpace Ξ]
    (μ:Measure Ω)[IsProbabilityMeasure μ](ν:Measure Ξ)[IsProbabilityMeasure ν]
    (F:ℕ→Ω→Ξ)(mp:∀n,MeasurePreserving (F n) μ ν){s:ℝ}(sp:0<s)(one:s≤1)
    (G H:ℕ→Set Ξ)(mg:∀n,MeasurableSet (G n))(mh:∀n,MeasurableSet (H n))
    (cond:eventCauchy μ (fun n=>F n ⁻¹' G (subMesh s n)))
    (obs:eventCauchy μ (fun n=>F n ⁻¹' H (subMesh s n)))
    {c:ℝ}(cp:0<c)(floor:∀ᶠ n in atTop,c≤ν.real (G n)):
    ∃d:ℝ,c≤d ∧ Tendsto (fun n=>ν.real (G n)) atTop (𝓝 d) ∧
       ∃v:ℝ,0≤v ∧ v≤1 ∧ Tendsto (fun n=>ν.real (G n∩H n)/ν.real (G n)) atTop (𝓝 v):=by
  obtain ⟨d,hd⟩:=eventCauchy_has_mass μ cond
  have den:Tendsto (fun n=>ν.real (G n)) atTop (𝓝 d):=
    from_one_dilation _ sp one (hd.congr (fun n=>(mp n).measureReal_preimage (mg _).nullMeasurableSet))
  have lo:c≤d:=le_of_tendsto_of_tendsto tendsto_const_nhds den floor
  have dp:=cp.trans_le lo
  obtain ⟨u,hu⟩:=eventCauchy_has_mass μ (meet_events_cauchy μ cond obs)
  have joint:Tendsto (fun n=>ν.real (G n∩H n)) atTop (𝓝 u):=
    from_one_dilation _ sp one (hu.congr (fun n=>(mp n).measureReal_preimage ((mg _).inter (mh _)).nullMeasurableSet))
  refine ⟨d,lo,den,u/d,?_,?_,joint.div den dp.ne'⟩
  · exact div_nonneg (le_of_tendsto_of_tendsto tendsto_const_nhds joint (Eventually.of_forall (fun n=>measureReal_nonneg))) dp.le
  exact (div_le_one dp).mpr (le_of_tendsto_of_tendsto joint den (Eventually.of_forall (fun n=>measureReal_mono inter_subset_left)))

#print axioms conditioned_prices_from_one_scale
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
