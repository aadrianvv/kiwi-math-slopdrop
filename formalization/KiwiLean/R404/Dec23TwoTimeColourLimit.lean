import KiwiLean.R404.Dec23BicolourWeakLaw
/-! Flip two possibly dependent snapshots jointly, with their original
dependence intact. The observation can be any pair of microscopic
site configurations, not necessarily independently distributed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter MeasureTheory SquareDuality
open scoped ENNReal Topology
local instance stateSecondCountable : SecondCountableTopology State := (GPSQuad.quad_state_compact_metric (X:=Plane)).2.2
local instance pairSecondCountable : SecondCountableTopology (State×State) := inferInstance
def twoHeads (R:ℝ)(rp:0<R)(w:Config×Config):State×State:=(encode R rp w.1,encode R rp w.2)
def twoMates (x:State×State):State×State:=(colourMate x.1,colourMate x.2)
def twoTails (R:ℝ)(rp:0<R)(w:Config×Config):State×State:=(encode R rp (KiwiLean.R398.flipColors w.1),encode R rp (KiwiLean.R398.flipColors w.2))
def doubleRead (R:ℝ)(rp:0<R)(w:Config×Config): (State×State)×(State×State):=(twoHeads R rp w,twoTails R rp w)
theorem continuous_doubleRead (R:ℝ)(rp:0<R):Continuous (doubleRead R rp):=by
  have E:=continuous_encode R rp
  have F:=E.comp continuous_physical_flip
  exact ((E.comp continuous_fst).prodMk (E.comp continuous_snd)).prodMk ((F.comp continuous_fst).prodMk (F.comp continuous_snd))
theorem measurable_twoMates:Measurable twoMates:=
  (colourMate_measurable.comp measurable_fst).prodMk (colourMate_measurable.comp measurable_snd)
theorem doubleRead_fst (R:ℝ)(rp:0<R)(p:ProbabilityMeasure (Config×Config)):
    (p.map (doubleRead R rp)).map Prod.fst=p.map (twoHeads R rp):=by
  apply Subtype.ext
  change ((p:Measure (Config×Config)).map (doubleRead R rp)).map Prod.fst=_
  rw [Measure.map_map measurable_fst (continuous_doubleRead R rp).measurable];rfl

theorem physical_two_time_colour_limit {ι:Type*}{l:Filter ι}[l.IsCountablyGenerated]
    (R:ι→ℝ)(rp:∀i,0<R i)(big:Tendsto R l atTop)(p:ι→ProbabilityMeasure (Config×Config))(m:ProbabilityMeasure (State×State))
    (first:Tendsto (fun i=>(p i).map (twoHeads (R i) (rp i))) l (𝓝 m)):
    Tendsto (fun i=>(p i).map (doubleRead (R i) (rp i))) l (𝓝 (m.map (fun x=>(x,twoMates x)))):=by
  refine GPSRead.cofinal_weak_records _ m ?_ twoMates measurable_twoMates univ (by simp)
    (fun i=>range (doubleRead (R i) (rp i))) (Eventually.of_forall (fun i=>?_)) ?_
  · simpa only [doubleRead_fst] using first
  · change ((p i:Measure (Config×Config)).map (doubleRead (R i) (rp i))) (range _)ᶜ=0
    rw [Measure.map_apply (continuous_doubleRead _ _).measurable (isCompact_range (continuous_doubleRead _ _)).isClosed.measurableSet.compl]
    simp
  · intro x _ y j div v actual lim
    let r:=R∘j
    have rBig:Tendsto r atTop atTop:=big.comp div
    choose w hw using actual
    have firstPair (k:ℕ):(v k |>.1.1,v k |>.2.1)∈physicalPairs (r k):=by
      have rk:0<r k:=rp (j k)
      rw [←hw k,physicalPairs,dite_eq_left rk]
      exact mem_range_self (w k).1
    have secondPair (k:ℕ):(v k |>.1.2,v k |>.2.2)∈physicalPairs (r k):=by
      have rk:0<r k:=rp (j k)
      rw [←hw k,physicalPairs,dite_eq_left rk]
      exact mem_range_self (w k).2
    have low:=limit_fineGraph rBig firstPair ((lim.fst_nhds.fst_nhds).prodMk_nhds (lim.snd_nhds.fst_nhds))
    have high:=limit_fineGraph rBig secondPair ((lim.fst_nhds.snd_nhds).prodMk_nhds (lim.snd_nhds.snd_nhds))
    exact Prod.ext (colourMate_on_graph _ _ low).symm (colourMate_on_graph _ _ high).symm

theorem physical_two_time_flip {ι:Type*}{l:Filter ι}[l.IsCountablyGenerated]
    (R:ι→ℝ)(rp:∀i,0<R i)(big:Tendsto R l atTop)(p:ι→ProbabilityMeasure (Config×Config))(m:ProbabilityMeasure (State×State))
    (first:Tendsto (fun i=>(p i).map (twoHeads (R i) (rp i))) l (𝓝 m)):
    Tendsto (fun i=>(p i).map (twoTails (R i) (rp i))) l (𝓝 (m.map twoMates)):=by
  have H:=((ProbabilityMeasure.continuous_map (continuous_snd:Continuous (@Prod.snd (State×State) (State×State)))).tendsto _).comp
    (physical_two_time_colour_limit R rp big p m first)
  have last:(m.map (fun x=>(x,twoMates x))).map Prod.snd=m.map twoMates:=by
    apply Subtype.ext
    have mf:Measurable (fun x:State×State=>(x,twoMates x)):=measurable_id.prodMk measurable_twoMates
    change ((m:Measure (State×State)).map _).map Prod.snd=(m:Measure (State×State)).map twoMates
    rw [Measure.map_map measurable_snd mf];rfl
  rw [last] at H
  apply H.congr
  intro i
  apply Subtype.ext
  change ((p i:Measure (Config×Config)).map (doubleRead (R i) (rp i))).map Prod.snd=_
  rw [Measure.map_map measurable_snd (continuous_doubleRead _ _).measurable];rfl
#print axioms physical_two_time_colour_limit
#print axioms physical_two_time_flip
end KiwiLean.R404.Triangular.GPSPlane