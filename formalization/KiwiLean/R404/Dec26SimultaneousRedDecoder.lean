import KiwiLean.R404.Dec26ConditionalRedTransfer
import KiwiLean.R404.Dec26OrdinaryLiteralAllWidths
/-! One red aperture family, all unconditioned Boolean prices and all
same-sample conditioned comparisons together. No choice of a new
geometry after the decision. Conditional limits are asserted only
for conditions actually determined by this panel. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open IntegerBags TopologicalSpace GPSPlane.CCKInterface
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
noncomputable section
variable {X Z E : Type*} [MetricSpace Z] [SecondCountableTopology Z]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem simultaneous_red_decoder {I:Type}{F:I→ ℕ→ Set Config}{δ η h c:ℝ}
    (S:WhitePanelSimulator (siteLaw critical) F δ)
    (ν:Measure E)[IsProbabilityMeasure ν](compactify:(ℝ×ℝ)→ X)(loops:ℕ→ Config→ E)(J:E→ E)
    (native:ClippedPresentation (Z:=Z) mesh compactify loops J)
    (source:∀a b o:ℝ×ℝ,aboutKernel o a b→ OrdinaryRedRoom ν loops a b)
    (loss:thinPortLoss (siteLaw critical) (fun j=>(S.pattern j).asOrdinary) η)
    (dp:0≤δ)(np:0<η)(hp:0<h)(cp:0<c):
    ∃d:S.Slot→ ℝ,(∀j,0<d j ∧ d j<h) ∧ (∀test:(I→Prop)→Prop,∃p:ℝ,
      Tendsto (fun n=>(siteLaw critical).real {ω|test (fun i=>S.softRead d i n ω)}) atTop (𝓝 p)) ∧
      ∀ᶠ n:ℕ in atTop,∀A:Set Config,c≤(siteLaw critical).real A→ ∀f:Config→ (I→ Prop)→ Prop,
        |(siteLaw critical).real (A∩{ω|f ω (fun i=>ω∈F i (S.k*(n+1)))})/(siteLaw critical).real A-
         (siteLaw critical).real (A∩{ω|f ω (fun i=>S.softRead d i n ω)})/(siteLaw critical).real A|
          ≤(δ+η)/c:=by
  let _ : Fintype S.Slot:=S.finite
  let Q:=fun j:S.Slot=>(S.pattern j).asOrdinary
  obtain ⟨b,bp,control⟩:=loss
  have positive:0<min h b:=lt_min hp bp
  obtain ⟨d,size,all⟩:=literal_red_common_widths ν compactify loops J native source Q positive
  refine ⟨d,fun j=>⟨(size j).1,(size j).2.trans_le (min_le_left ..)⟩,?_,?_⟩
  · intro test
    let decidePanel:=fun bits:S.Slot→Bool=>test (fun i=>S.accept i (fun j=>bits j=true))
    obtain ⟨p,lim⟩:=all decidePanel
    refine ⟨p,lim.congr (fun n=>?_)⟩
    congr 1
    ext ω
    simp only [mem_ofPred_eq,decidePanel,Q,WhitePanelSimulator.softRead,decide_eq_true_eq]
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

/-- Every conditional price on the *same* half-open observable vector
exists once the entire joint event law is known; arbitrary extrinsic
conditions cannot be priced this way without their joint law. -/
theorem conditional_prices_from_all {Ω I:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (bits:ℕ→Ω→I→Prop)
    (price:∀f:(I→Prop)→Prop,∃p:ℝ,Tendsto (fun n=>μ.real {ω|f (bits n ω)}) atTop (𝓝 p))
    (cond score:(I→Prop)→Prop){c:ℝ}(p:0<c)
    (floor:∀ᶠ n:ℕ in atTop,c≤μ.real {ω|cond (bits n ω)}):
    ∃v:ℝ,Tendsto (fun n=>μ.real {ω|cond (bits n ω) ∧ score (bits n ω)}/μ.real {ω|cond (bits n ω)})
      atTop (𝓝 v):=by
  obtain ⟨a,anum⟩:=price (fun v=>cond v ∧ score v)
  obtain ⟨b,den⟩:=price cond
  have pos:0<b:=by
    by_contra! h
    obtain ⟨_,lb,ub⟩:=(floor.and (den.eventually_lt_const (lt_of_le_of_lt h p))).exists
    exact (not_lt_of_ge lb) ub
  exact ⟨a/b,anum.div den pos.ne'⟩

#print axioms simultaneous_red_decoder
#print axioms conditional_prices_from_all
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
