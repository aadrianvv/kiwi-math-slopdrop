import KiwiLean.R404.Dec23BicolourModulus
/-! An arbitrary (not necessarily Bernoulli) microscopic law does not
lose the opposite colour in its one-colour weak quad limit. The Borel
companion is UNIVERSAL. Convergence of one marginal on any diverging
mesh gives graph-supported joint convergence, including the other
colour. No separate coupling or regularity of a sharp indicator. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter MeasureTheory SquareDuality
open scoped ENNReal Topology
theorem continuous_physical_flip:Continuous KiwiLean.R398.flipColors:=
  continuous_pi (fun i=>(continuous_of_discreteTopology (f:=Bool.not)).comp (continuous_apply i))
theorem continuous_bicolour (R:ℝ)(rp:0<R):Continuous (bicolour R rp):=
  (continuous_encode R rp).prodMk ((continuous_encode R rp).comp continuous_physical_flip)

theorem bicolour_fst (R:ℝ)(rp:0<R)(p:ProbabilityMeasure Config):
    (p.map (bicolour R rp)).map Prod.fst=p.map (encode R rp):=by
  apply Subtype.ext
  change ((p:Measure Config).map (bicolour R rp)).map Prod.fst=(p:Measure Config).map (encode R rp)
  rw [Measure.map_map measurable_fst (continuous_bicolour R rp).measurable]
  rfl
theorem bicolour_realized (R:ℝ)(rp:0<R)(p:ProbabilityMeasure Config):
    ((p.map (bicolour R rp)):Measure (State×State)) (physicalPairs R)ᶜ=0:=by
  rw [physicalPairs,dite_eq_left rp]
  change ((p:Measure Config).map (bicolour R rp)) (range (bicolour R rp))ᶜ=0
  rw [Measure.map_apply (continuous_bicolour R rp).measurable (isCompact_range (continuous_bicolour R rp)).isClosed.measurableSet.compl]
  simp

/-- This deterministic Borel selector depends only on the mesh encodings, not
on the probability laws. It is the true conjugate colour on every fine graph. -/
def colourMate:State→State:=(measurable_companion (closed_fineGraph physicalPairs)
  (fun _ _ _=>fine_unique bicolour_uniform)).choose
theorem colourMate_measurable:Measurable colourMate:=(measurable_companion (closed_fineGraph physicalPairs)
  (fun _ _ _=>fine_unique bicolour_uniform)).choose_spec.1
theorem colourMate_on_graph (x y:State)(xy:(x,y)∈fineGraph physicalPairs):colourMate x=y:=
  (measurable_companion (closed_fineGraph physicalPairs) (fun _ _ _=>fine_unique bicolour_uniform)).choose_spec.2 x y xy

theorem physical_colour_pair_limit {ι:Type*}{l:Filter ι}[l.IsCountablyGenerated]
    (R:ι→ℝ)(rp:∀i,0<R i)(big:Tendsto R l atTop)(p:ι→ProbabilityMeasure Config)(m:ProbabilityMeasure State)
    (first:Tendsto (fun i=>(p i).map (encode (R i) (rp i))) l (𝓝 m)):
    Tendsto (fun i=>(p i).map (bicolour (R i) (rp i))) l (𝓝 (m.map (fun x=>(x,colourMate x)))):=by
  refine GPSRead.cofinal_weak_records _ m ?_ colourMate colourMate_measurable univ (by simp)
    (fun i=>physicalPairs (R i)) (Eventually.of_forall (fun i=>bicolour_realized _ _ (p i))) ?_
  · simpa only [bicolour_fst] using first
  · intro x _ y j div v actual lim
    exact (colourMate_on_graph x y (limit_fineGraph (big.comp div) actual lim)).symm

theorem physical_opposite_limit {ι:Type*}{l:Filter ι}[l.IsCountablyGenerated]
    (R:ι→ℝ)(rp:∀i,0<R i)(big:Tendsto R l atTop)(p:ι→ProbabilityMeasure Config)(m:ProbabilityMeasure State)
    (first:Tendsto (fun i=>(p i).map (encode (R i) (rp i))) l (𝓝 m)):
    Tendsto (fun i=>(p i).map (fun w=>encode (R i) (rp i) (KiwiLean.R398.flipColors w))) l (𝓝 (m.map colourMate)):=by
  have H:=((ProbabilityMeasure.continuous_map (continuous_snd:Continuous (@Prod.snd State State))).tendsto _).comp
    (physical_colour_pair_limit R rp big p m first)
  have last:(m.map (fun x=>(x,colourMate x))).map Prod.snd=m.map colourMate:=by
    apply Subtype.ext
    change ((m:Measure State).map (fun x=>(x,colourMate x))).map Prod.snd=(m:Measure State).map colourMate
    have graf:Measurable (fun x:State=>(x,colourMate x)):=measurable_id.prodMk colourMate_measurable
    rw [Measure.map_map measurable_snd graf];rfl
  rw [last] at H
  apply H.congr
  intro i
  apply Subtype.ext
  change ((p i:Measure Config).map (bicolour (R i) (rp i))).map Prod.snd=_
  rw [Measure.map_map measurable_snd (continuous_bicolour _ _).measurable]
  rfl

#print axioms physical_colour_pair_limit
#print axioms physical_opposite_limit
end KiwiLean.R404.Triangular.GPSPlane