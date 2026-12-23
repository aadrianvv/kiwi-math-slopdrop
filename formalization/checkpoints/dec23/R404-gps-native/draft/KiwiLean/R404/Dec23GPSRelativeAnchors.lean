import KiwiLean.R404.Dec23GPSIndependentPhysicalClocks
import KiwiLean.R404.TriangularAnnularTrialsHarris

/-! A true success at a fixed signed tilt need NOT pay the absolute
probability of a missing anchoring circuit. For positive times, condition
on the genuine independent folded clocks and use Bernoulli Harris in
the original critical field. For negative times apply Harris directly
to that single Bernoulli slice. The chosen anchors lie below the full
and cutoff states at the observation time. No false monotonicity of a
dynamically selected cutoff event is used. -/
noncomputable section
open Real Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSMarks

private theorem product_under {Y:Type*} [MeasurableSpace Y]
    (μ:Measure Config) [IsProbabilityMeasure μ] (ν:Measure Y) [IsProbabilityMeasure ν]
    (U:Set (Config×Y)) (m:MeasurableSet U):
    (μ.prod ν).real U=∫y,μ.real ((fun w=>(w,y)) ⁻¹' U) ∂ν:=by
  rw [measureReal_def,Measure.prod_apply_symm m]
  exact (integral_toReal (measurable_measure_prodMk_right m).aemeasurable (Eventually.of_forall (fun _=>measure_lt_top _ _))).symm

theorem fiber_harris {Y:Type*} [MeasurableSpace Y] (p:Bias) (ν:Measure Y) [IsProbabilityMeasure ν]
    (A:Set (Config×Y)) (mA:MeasurableSet A) (S:Set Site) (sf:S.Finite)
    (loc:∀y,ReadsColors S ((fun w=>(w,y)) ⁻¹' A)) (mono:∀y,IncreasingColors ((fun w=>(w,y)) ⁻¹' A))
    (c:Site) (s N:ℕ) (sp:0<s) {β:ℝ} (β1:β≤1)
    (rsw:∀k:Fin N,β≤(siteLaw p).real (openSurroundingCircuit c (annularTrialScale s k))):
    ((siteLaw p).prod ν).real (A∩Prod.fst ⁻¹' (anyAnnularTrial c s N)ᶜ)≤
      ((siteLaw p).prod ν).real A*(1-β)^N:=by
  let B:Set (Config×Y):=Prod.fst ⁻¹' (anyAnnularTrial c s N)ᶜ
  have mb:MeasurableSet B:=measurable_fst (((readsColors_anyAnnularTrial _ _ _).measurableSet (finite_allTrialBits _ _ _)).compl)
  let g:=fun y:Y=>(siteLaw p).real ((fun w=>(w,y)) ⁻¹' A)
  have mg:Measurable g:=(measurable_measure_prodMk_right mA).ennreal_toReal
  have ig:Integrable g ν:=Integrable.of_bound mg.aestronglyMeasurable 1 (Eventually.of_forall (fun y=>by rw [Real.norm_of_nonneg measureReal_nonneg];exact measureReal_le_one))
  change ((siteLaw p).prod ν).real (A∩B)≤_
  rw [product_under _ _ _ (mA.inter mb),product_under _ _ _ mA,←integral_mul_const]
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _=>measureReal_nonneg)) (ig.mul_const _) (Eventually.of_forall _)
  intro y
  exact measureReal_condition_inter_noAnnularTrial_le p c sf (loc y) (mono y) sp β1 rsw

theorem relative_positive_anchor {r t:ℝ} (hr:0≤r) (ht:0≤t)
    (E:Set Config) {S:Set Site} (sf:S.Finite) (loc:ReadsColors S E) (mono:IncreasingColors E)
    (c:Site) (s N:ℕ) (sp:0<s) {β:ℝ} (β1:β≤1)
    (rsw:∀k:Fin N,β≤(siteLaw half).real (openSurroundingCircuit c (annularTrialScale s k))):
    markLaw.real {m|process r hr m t∈E ∧ configuration half m∉anyAnnularTrial c s N}≤
      (siteLaw (biasAt r hr t)).real E*(1-β)^N:=by
  let q:=activatedBias r t hr ht
  let add:=fun v:Config×Marks=>fun i=>v.1 i || configuration q v.2 i
  have ma:Measurable add:=by
    apply Measurable.of_eval
    intro i
    let pair:Config×Marks→Bool×Bool:=fun v=>(v.1 i,configuration q v.2 i)
    have m1:Measurable (fun v:Config×Marks=>v.1 i):=(measurable_pi_apply i).comp measurable_fst
    have m2:Measurable (fun v:Config×Marks=>configuration q v.2 i):=
      (measurable_pi_apply i).comp ((measurePreserving_configuration q).measurable.comp measurable_snd)
    exact (measurable_of_countable (fun a:Bool×Bool=>a.1 || a.2)).comp (m1.prodMk m2)
  let A:=add ⁻¹' E
  have mA:MeasurableSet A:=ma (loc.measurableSet sf)
  have eq(m:Marks):process r hr m t=add (splitField m):=by
    rw [process_from_split];funext i;simp only [signedStep,dite_eq_right (not_lt.mpr ht),add,configuration,q]
  have F:MeasurePreserving (add ∘ splitField) markLaw (siteLaw (biasAt r hr t)):=by
    rw [show add ∘ splitField=(fun m=>process r hr m t) from funext (fun m=>(eq m).symm)]
    exact measurePreserving_configuration _
  have B:((siteLaw half).prod markLaw).real A=(siteLaw (biasAt r hr t)).real E:=
    (physical_split_field.measureReal_preimage mA.nullMeasurableSet).symm.trans (F.measureReal_preimage (loc.measurableSet sf).nullMeasurableSet)
  have H:=fiber_harris half markLaw A mA S sf
    (fun u _ _ h=>loc (fun i hi=>congrArg (fun b=>b || configuration q u i) (h hi)))
    (fun u _ _ he hh=>mono he (fun i hi=>by
       change (_ || configuration q u i)=true at hi ⊢
       simp only [Bool.or_eq_true] at hi ⊢;exact hi.imp (hh i) id))
    c s N sp β1 rsw
  rw [B] at H
  have me:MeasurableSet (anyAnnularTrial c s N):=(readsColors_anyAnnularTrial _ _ _).measurableSet (finite_allTrialBits _ _ _)
  refine (le_of_eq ?_).trans H
  rw [←physical_split_field.measureReal_preimage (mA.inter (measurable_fst me.compl)).nullMeasurableSet]
  apply congrArg markLaw.real
  ext m;exact and_congr_left (fun _=>by rw [eq];rfl)

theorem relative_negative_anchor {r t:ℝ} (hr:0≤r)
    (E:Set Config) {S:Set Site} (sf:S.Finite) (loc:ReadsColors S E) (mono:IncreasingColors E)
    (c:Site) (s N:ℕ) (sp:0<s) {β:ℝ} (β1:β≤1)
    (rsw:∀k:Fin N,β≤(siteLaw (biasAt r hr t)).real (openSurroundingCircuit c (annularTrialScale s k))):
    markLaw.real {m|process r hr m t∈E ∧ process r hr m t∉anyAnnularTrial c s N}≤
      (siteLaw (biasAt r hr t)).real E*(1-β)^N:=by
  have me:MeasurableSet (anyAnnularTrial c s N):=(readsColors_anyAnnularTrial _ _ _).measurableSet (finite_allTrialBits _ _ _)
  exact ((measurePreserving_configuration (biasAt r hr t)).measureReal_preimage ((loc.measurableSet sf).inter me.compl).nullMeasurableSet).le.trans
    (measureReal_condition_inter_noAnnularTrial_le _ c sf loc mono sp β1 rsw)

#print axioms fiber_harris
#print axioms relative_positive_anchor
#print axioms relative_negative_anchor
end KiwiLean.R404.Triangular.GPSMarks
