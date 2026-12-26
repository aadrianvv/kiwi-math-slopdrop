import KiwiLean.R404.Dec26PositiveRoadConditionalLaw

/-! A coverage-only criterion for true conditional panel limits. For
each accuracy pick one fixed, physically contained finite road
programme; only its *unconditional scalar mass deficit* is tested.
No admissible-observation-by-observation coverage or coupling between
meshes is required. The programmes need not be nested. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead TopologicalSpace CCKInterface
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
variable {X Z E:Type*} [MetricSpace Z] [SecondCountableTopology Z] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem measurable_true_decision {I:Type*}[Fintype I](Q:I→Query)(score:(I→Bool)→Prop)(n:ℕ):
    MeasurableSet (trueDecision Q score n):=by
  let bits (u:Config)(i:I):Bool:=decide (u∈(Q i).hit n)
  have mb:Measurable bits:=by
    apply Measurable.of_eval
    intro i
    have eqn:(fun u=>bits u i)=(fun u=>if u∈(Q i).hit n then true else false):=by
      funext u;by_cases z:u∈(Q i).hit n <;> simp [bits,z]
    rw [eqn]
    exact Measurable.ite (measurable_colourCross ..) measurable_const measurable_const
  exact (Set.to_countable {b:I→Bool|score b}).measurableSet.preimage mb

def ContainedRoadCover (G:ℕ→Set Config):Prop:=
 ∀ε:ℝ,0<ε→∃j:ℕ,∃C:Fin j→Query,∃test:(Fin j→Bool)→Prop,∀ᶠ n:ℕ in atTop,
   trueDecision C test n⊆G n ∧
   (siteLaw critical).real (G n)-(siteLaw critical).real (trueDecision C test n)≤ε

private theorem cofinal_targets (a:ℕ→ℝ)(h:∀δ:ℝ,0<δ→∃b:ℕ→ℝ,∃t:ℝ,
    Tendsto b atTop (𝓝 t) ∧ ∀ᶠ n:ℕ in atTop,dist (a n) (b n)≤δ):
    ∃p:ℝ,Tendsto a atTop (𝓝 p):=by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  have pos:0<ε/5:=by linarith
  obtain ⟨b,t,conv,near⟩:=h _ pos
  obtain ⟨N,H⟩:=eventually_atTop.mp (near.and (Metric.tendsto_nhds.mp conv _ pos))
  refine ⟨N,fun m hm n hn=>?_⟩
  have ma:=H m hm;have na:=H n hn
  linarith only [ma.1,ma.2,na.1,na.2,dist_triangle (a m) (b m) t,
    dist_triangle (a n) (b n) t,dist_triangle_right (a m) (a n) t,ep]

theorem conditional_laws_from_ordinary_scalar_cover {I:Type*}[Fintype I](Q:I→Query)(G:ℕ→Set Config)
    (cover:ContainedRoadCover G){c:ℝ}(cp:0<c)(floor:∀ᶠ n:ℕ in atTop,c≤(siteLaw critical).real (G n))
    (ν:Measure E)[IsProbabilityMeasure ν](compactify:(ℝ×ℝ)→X)(loops:ℕ→Config→E)(flip:E→E)
    (native:ClippedPresentation (Z:=Z) mesh compactify loops flip)
    (source:∀a b o:ℝ×ℝ,aboutKernel o a b→OrdinaryRedRoom ν loops a b):
    ∃p:ℝ,c≤p ∧ Tendsto (fun n=>(siteLaw critical).real (G n)) atTop (𝓝 p) ∧
     ∀score:(I→Bool)→Prop,∃v:ℝ,Tendsto (fun n=>
      (siteLaw critical).real (G n∩trueDecision Q score n)/(siteLaw critical).real (G n)) atTop (𝓝 v):=by
  let μ:=siteLaw critical
  have hit(score:(I→Bool)→Prop):∃v:ℝ,
      Tendsto (fun n=>μ.real (G n∩trueDecision Q score n)) atTop (𝓝 v):=by
    apply cofinal_targets
    intro ε ep
    obtain ⟨j,C,test,good⟩:=cover ε ep
    let B n:=trueDecision C test n
    let H n:=trueDecision Q score n
    obtain ⟨t,raw⟩:=finite_sharp_from_literal_red_law ν compactify loops flip native source
       (Sum.elim Q C) (fun bits=>test (fun j=>bits (Sum.inr j)) ∧ score (fun i=>bits (Sum.inl i)))
    refine ⟨fun n=>μ.real (B n∩H n),t,raw.congr (fun n=>?_),?_⟩
    · apply congrArg μ.real
      ext u
      simp [B,H,trueDecision]
      apply and_congr
      · apply iff_of_eq
        apply congrArg test
        funext j
        exact Bool.decide_congr Iff.rfl
      apply iff_of_eq
      apply congrArg score
      funext i
      exact Bool.decide_congr Iff.rfl
    filter_upwards [good] with n ok
    have inc:B n⊆G n:=ok.1
    have gap:=measureReal_inter_add_sdiff (μ:=μ) (s:=G n) (measurable_true_decision C test n)
    change μ.real (G n∩B n)+μ.real (G n\B n)=μ.real (G n) at gap
    rw [inter_eq_right.mpr inc] at gap
    have low:μ.real (B n∩H n)≤μ.real (G n∩H n):=measureReal_mono (inter_subset_inter inc Subset.rfl)
    have hi:μ.real (G n∩H n)≤μ.real (B n∩H n)+μ.real (G n\B n):=by
      apply (measureReal_mono (s₂:=(B n∩H n)∪(G n\B n)) ?_).trans (measureReal_union_le ..)
      intro u z
      by_cases good:u∈B n
      · exact .inl ⟨good,z.2⟩
      exact .inr ⟨z.1,good⟩
    have missed:μ.real (G n)-μ.real (B n)≤ε:=ok.2
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr low)]
    linarith only [hi,gap,missed]
  obtain ⟨p,hp⟩:=hit (fun _=>True)
  have den:Tendsto (fun n=>μ.real (G n)) atTop (𝓝 p):=by simpa [trueDecision] using hp
  have lower:c≤p:=le_of_tendsto_of_tendsto tendsto_const_nhds den floor
  refine ⟨p,lower,den,?_⟩
  intro score
  obtain ⟨d,hd⟩:=hit score
  exact ⟨d/p,hd.div den (cp.trans_le lower).ne'⟩

#print axioms conditional_laws_from_ordinary_scalar_cover
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
