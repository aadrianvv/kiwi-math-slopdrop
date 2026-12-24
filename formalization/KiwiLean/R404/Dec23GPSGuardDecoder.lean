import KiwiLean.R404.Dec23GPSQuadLawFromCrossings
import KiwiLean.R404.Dec23GPSLimitFromCutoffs

/-! A finite robust-guard truth table is enough: it need not give the true
crossing of even one predetermined quad. Choose one hereditary state
compatible with the *two-sided guard sandwich*; all such states are close.
The resulting common finite decoder has a moving weak law whenever its
finite Boolean input does. No null frontier for an arbitrary chart side. -/
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Metric Function
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSHereditary GPSQuad

def compatible {d:Set (Quad Plane)} (G:Finset (Guard Robust d)) (h:G→Bool) (x:State):Prop:=
  ∀g:G,(g.val.val.2∈x.crossed→h g=true) ∧ (h g=true→g.val.val.1∈x.crossed)

def decoder {d:Set (Quad Plane)} (G:Finset (Guard Robust d)) (h:G→Bool):State:=
  if H:∃x,compatible G h x then H.choose else Classical.choice stateNonempty

theorem finite_guard_decoder (d:Set (Quad Plane)) (hd:Dense d) {δ:ℝ} (pos:0<δ):
    ∃G:Finset (Guard Robust d),∀x:State,∀h:G→Bool,compatible G h x→dist x (decoder G h)<δ:=by
  have op:IsOpen {p:State×State|dist p.1 p.2<δ}:=isOpen_lt continuous_dist continuous_const
  obtain ⟨G,guards⟩:=finite_guard_pairs hd op (by intro a;change dist a a<δ;simpa using pos)
  refine ⟨G,?_⟩;intro x h hx
  let y:=decoder G h
  have yes:∃a,compatible G h a:=⟨x,hx⟩
  have hy:compatible G h y:=by dsimp only [y,decoder];rw [dite_eq_left yes];exact yes.choose_spec
  by_contra far
  obtain ⟨g,gg,alarm⟩:=guards x y (show (x,y)∉{p:State×State|dist p.1 p.2<δ} from far)
  let a:G:=⟨g,gg⟩
  rcases alarm with ⟨yesX,noY⟩|⟨yesY,noX⟩
  · exact noY ((hy a).2 ((hx a).1 yesX))
  · exact noX ((hx a).2 ((hy a).1 yesY))

theorem decoded_coupling {Ω:Type*} [MeasurableSpace Ω] (μ:ProbabilityMeasure Ω)
    {d:Set (Quad Plane)} (G:Finset (Guard Robust d)) {δ:ℝ}
    (ctrl:∀x:State,∀h:G→Bool,compatible G h x→dist x (decoder G h)<δ)
    (x:Ω→State) (mx:Measurable x) (h:Ω→G→Bool) (mh:Measurable h)
    (risk:(μ:Measure Ω) {w|¬compatible G (h w) (x w)}≤ENNReal.ofReal δ):
    GPSCutoff.CoupledWithin (μ.map x) ((μ.map h).map (decoder G)) δ:=by
  let z:=fun w=>decoder G (h w)
  have mz:Measurable z:=(measurable_of_countable (decoder G)).comp mh
  let K:=μ.map (fun w=>(x w,z w))
  refine ⟨K,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · change ((μ:Measure Ω).map (fun w=>(x w,z w))).map Prod.fst=(μ:Measure Ω).map x
    rw [Measure.map_map measurable_fst (mx.prodMk mz)];rfl
  · change ((μ:Measure Ω).map (fun w=>(x w,z w))).map Prod.snd=((μ:Measure Ω).map h).map (decoder G)
    rw [Measure.map_map measurable_snd (mx.prodMk mz),Measure.map_map (measurable_of_countable _) mh];rfl
  · change ((μ:Measure Ω).map (fun w=>(x w,z w))) {p|δ<dist p.1 p.2}≤_
    rw [Measure.map_apply (mx.prodMk mz) (measurableSet_lt measurable_const (measurable_fst.dist measurable_snd))]
    apply (measure_mono ?_).trans risk
    intro w bad ok;exact (ctrl _ _ ok).asymm bad

/-- The reduced input is finite probabilities of the actual unmarked-cell
truth tables and a buffered error estimate, not weak convergence of the
lattice trajectory or even the probability of a sharp quad crossing. -/
theorem law_of_guarded_tables {Ω I:Type*} [MeasurableSpace Ω] (μ:ProbabilityMeasure Ω)
    (l:Filter I) [NeBot l] (x:I→Ω→State) (mx:∀i,Measurable (x i))
    (d:Set (Quad Plane)) (hd:Dense d)
    (oracle:∀δ>0,∀G:Finset (Guard Robust d),∃h:I→Ω→G→Bool,(∀i,Measurable (h i)) ∧
      (∀b:G→Bool,∃t:ℝ,Tendsto (fun i=>(μ:Measure Ω).real {w|h i w=b}) l (𝓝 t)) ∧
      ∀ᶠ i in l,(μ:Measure Ω) {w|¬compatible G (h i w) (x i w)}≤ENNReal.ofReal δ):
    ∃law:ProbabilityMeasure State,Tendsto (fun i=>μ.map (x i)) l (𝓝 law):=by
  apply GPSCutoff.exists_weak_limit_of_coupled_cutoffs
  intro δ pos
  obtain ⟨G,ctrl⟩:=finite_guard_decoder d hd pos
  obtain ⟨h,mh,atoms,risks⟩:=oracle δ pos G
  let V:=fun i=>μ.map (h i)
  have conv:∃v,Tendsto V l (𝓝 v):=by
    apply GPSCutoff.finite_law_of_atoms
    intro b;obtain ⟨t,lim⟩:=atoms b
    refine ⟨t,lim.congr (fun i=>?_)⟩
    change (μ:Measure Ω).real {w|h i w=b}=((μ:Measure Ω).map (h i)).real {b}
    rw [map_measureReal_apply (mh i) (measurableSet_singleton _)];rfl
  obtain ⟨v,L⟩:=conv
  have continuous:Continuous (decoder G):=continuous_of_discreteTopology
  refine ⟨fun i=>(V i).map (decoder G),v.map (decoder G),(ProbabilityMeasure.continuous_map continuous).continuousAt.tendsto.comp L,?_⟩
  filter_upwards [risks] with i risk
  exact decoded_coupling μ G ctrl (x i) (mx i) (h i) (mh i) risk

end KiwiLean.R404.Triangular.GPSPlane

#print axioms KiwiLean.R404.Triangular.GPSPlane.finite_guard_decoder
#print axioms KiwiLean.R404.Triangular.GPSPlane.decoded_coupling
#print axioms KiwiLean.R404.Triangular.GPSPlane.law_of_guarded_tables
