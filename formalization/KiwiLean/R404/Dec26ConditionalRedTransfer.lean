import KiwiLean.R404.Dec26SimulatorOpenRadii
import KiwiLean.R404.Dec25CorridorConditionalError
/-! Genuine ordinary single-colour source to actual conditional finite
simulator. Fix a decision whose unconditioned price is wanted; choose
one thin red aperture for every simulator input from the genuine
weak cluster law. At these SAME widths all other decisions, even
configuration-dependent, may be tested under any original positive-mass
conditioning event. No weak law for the CONDITIONED field is assumed. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open IntegerBags TopologicalSpace GPSPlane.CCKInterface
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
noncomputable section
variable {X Z E : Type*} [MetricSpace Z] [SecondCountableTopology Z]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- A purely finite single-field geometrical loss, not an hypothesis
that any crossing probability, conditional law or red cluster converges. -/
def thinPortLoss {I:Type}(μ:Measure Config)(Q:I→ IntegerBags.Query)(δ:ℝ):Prop:=
 ∃h:ℝ,0<h ∧ ∀d:I→ ℝ,(∀i,0<d i ∧ d i<h)→ ∀ᶠ n:ℕ in atTop,
   μ.real {ω|∃i,¬(ω∈(Q i).hit n↔ω∈(Q i).openAt (d i) (d i) n)}≤δ

theorem simulator_from_red_with_port_loss {I:Type}{F:I→ ℕ→ Set Config}{δ η h c:ℝ}
    (S:WhitePanelSimulator (siteLaw critical) F δ)
    (ν:Measure E)[IsProbabilityMeasure ν](compactify:(ℝ×ℝ)→ X)(loops:ℕ→ Config→ E)(J:E→ E)
    (native:ClippedPresentation (Z:=Z) mesh compactify loops J)
    (source:∀a b o:ℝ×ℝ,aboutKernel o a b→ OrdinaryRedRoom ν loops a b)
    (loss:thinPortLoss (siteLaw critical) (fun j=>(S.pattern j).asOrdinary) η)
    (test:(I→ Prop)→ Prop)(dp:0≤δ)(np:0<η)(hp:0<h)(cp:0<c):
    ∃d:S.Slot→ ℝ,(∀j,0<d j ∧ d j<h) ∧ (∃p:ℝ,
      Tendsto (fun n=>(siteLaw critical).real {ω|test (fun i=>S.softRead d i n ω)}) atTop (𝓝 p)) ∧
      ∀ᶠ n:ℕ in atTop,∀A:Set Config,c≤(siteLaw critical).real A→ ∀f:Config→ (I→ Prop)→ Prop,
        |(siteLaw critical).real (A∩{ω|f ω (fun i=>ω∈F i (S.k*(n+1)))})/(siteLaw critical).real A-
         (siteLaw critical).real (A∩{ω|f ω (fun i=>S.softRead d i n ω)})/(siteLaw critical).real A|
          ≤(δ+η)/c:=by
  let _ : Fintype S.Slot:=S.finite
  let Q:=fun j:S.Slot=>(S.pattern j).asOrdinary
  obtain ⟨b,bp,control⟩:=loss
  have positive:0<min h b:=lt_min hp bp
  obtain ⟨d,size,p,law⟩:=simulator_from_literal_red_weak S ν compactify loops J native source test positive
  refine ⟨d,fun j=>⟨(size j).1,(size j).2.trans_le (min_le_left ..)⟩,⟨p,law⟩,?_⟩
  have cost:=control d (fun j=>⟨(size j).1,(size j).2.trans_le (min_le_right ..)⟩)
  have raw:= (tendsto_add_atTop_nat 1).eventually S.mismatch
  filter_upwards [cost,raw] with n cal old
  let R:Set Config:={ω|∃i,¬(ω∈F i (S.k*(n+1))↔S.accept i (fun j=>ω∈(S.pattern j).event (n+1)))}
  let H:Set Config:={ω|∃j,¬(ω∈(Q j).hit n↔ω∈(Q j).openAt (d j) (d j) n)}
  have bad:(siteLaw critical).real (R∪H)≤δ+η:=(measureReal_union_le ..).trans (add_le_add old cal)
  intro A floor f
  have ap:=cp.trans_le floor
  apply (conditional_replacement (siteLaw critical) (B:=R∪H) ap ?_).trans
  · exact (div_le_div_of_nonneg_right bad ap.le).trans (div_le_div_of_nonneg_left (add_nonneg dp np.le) cp floor)
  intro ω _ safe
  have fresh:ω∉H:=fun z=>safe (Or.inr z)
  have oldok:ω∉R:=fun z=>safe (Or.inl z)
  have bits:(fun j=>ω∈(S.pattern j).event (n+1))=(fun j=>ω∈(Q j).openAt (d j) (d j) n):=by
    funext j
    apply propext
    exact not_not.mp (fun no=>fresh ⟨j,no⟩)
  have agree:(fun i=>ω∈F i (S.k*(n+1)))=(fun i=>S.softRead d i n ω):=by
    funext i
    apply propext
    have x:ω∈F i (S.k*(n+1))↔S.accept i (fun j=>ω∈(S.pattern j).event (n+1)):=
      not_not.mp (fun no=>oldok ⟨i,no⟩)
    exact x.trans (iff_of_eq (congrArg (S.accept i) bits))
  exact iff_of_eq (congrArg (f ω) agree)

#print axioms simulator_from_red_with_port_loss
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
