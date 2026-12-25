import KiwiLean.R007.RandomizedRawMarks
import KiwiLean.R007.OrdinaryRandomizedSmoothing
/-! Genuine bounded positive observables of *both entire ends* of the
actual retained white sheet. They may share arbitrary external
randomness (including stable entrance letters). This is sufficient for
the rounded entrance price times a smoothed macroscopic minimum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.P4a
open scoped ENNReal Topology

theorem two_threshold_price (a b:ℝ)(a0:0≤a)(a1:a≤1)(b0:0≤b)(b1:b≤1):
    (freshRampLevel.prod freshRampLevel).real {z:ℝ×ℝ|z.1≤a ∧ z.2≤b}=a*b:=by
  change ((freshRampLevel.prod freshRampLevel) (Iic a×ˢIic b)).toReal=a*b
  rw [Measure.prod_prod,freshRampLevel_price a0 a1,freshRampLevel_price b0 b1,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal a0,ENNReal.toReal_ofReal b0]

theorem actual_positive_observable_limit {Ω X:Type}[MeasurableSpace Ω][MeasurableSpace X]
    {P:Measure Ω}[IsProbabilityMeasure P](ν:Measure X)[IsProbabilityMeasure ν]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {R D η:ℝ}(hD:0≤D)(hη:0<η){α β:Type}[Countable α][Countable β]
    (u:α→Driving)(v:β→Driving)(su:∀i,sheetSupported (Ioc 0 R) (u i))
    (sv:∀i,sheetSupported (Ioc 0 R) (v i))
    (l:X×(α→ℝ)→ℝ)(r:X×(β→ℝ)→ℝ)(ml:Measurable l)(mr:Measurable r)
    (bl:∀z,l z∈Icc 0 1)(br:∀z,r z∈Icc 0 1)
    (T:ℕ→ℝ)(hT:Tendsto T atTop atTop):
    let A:=fun n=>{z:Ω|∀q:ℚ,J (interior (T n) (grid (T n) q)) z≤softProfile (T n) D η (grid (T n) q)}
    let E:=fun n x=>∫z in A n,l (x,rawCapRead J 0 u z)*r (x,rawCapRead J (T n-R) v z) ∂P
    ∃ c:ℝ,Tendsto (fun n=>(∫x,E n x ∂ν)/softMass P J (T n) D η) atTop (𝓝 c):=by
  intro A E
  let V:=freshRampLevel.prod freshRampLevel
  let L:Set ((X×(ℝ×ℝ))×(α→ℝ)):={z|z.1.2.1≤l (z.1.1,z.2)}
  let B:Set ((X×(ℝ×ℝ))×(β→ℝ)):={z|z.1.2.2≤r (z.1.1,z.2)}
  have lm:MeasurableSet L:=measurableSet_le (by fun_prop) (ml.comp (by fun_prop))
  have rm:MeasurableSet B:=measurableSet_le (by fun_prop) (mr.comp (by fun_prop))
  obtain ⟨c,H⟩:=actual_randomized_endpoint_limits (ν.prod V) law hD hη u v su sv lm rm T hT
  use c
  apply H.congr
  intro n
  congr 1
  let f:=fun x:X=>fun w:Ω=>l (x,rawCapRead J 0 u w)
  let g:=fun x:X=>fun w:Ω=>r (x,rawCapRead J (T n-R) v w)
  have fM(x:X):Measurable (f x):=ml.comp (measurable_const.prodMk (Measurable.of_eval (fun _=>eval_meas J _)))
  have gM(x:X):Measurable (g x):=mr.comp (measurable_const.prodMk (Measurable.of_eval (fun _=>eval_meas J _)))
  have am:MeasurableSet (A n):=by
    simp only [A,ofPred_forall];exact MeasurableSet.iInter (fun _=>measurableSet_le (eval_meas J _) measurable_const)
  let F:=fun n=>{z:(X×(ℝ×ℝ))×Ω|z.1.2.1≤l (z.1.1,rawCapRead J 0 u z.2) ∧
                  z.1.2.2≤r (z.1.1,rawCapRead J (T n-R) v z.2) ∧ z.2∈A n}
  have me:MeasurableSet (F n):=by
    have ll:Measurable (rawCapRead J 0 u):=Measurable.of_eval (fun _=>eval_meas J _)
    have rr:Measurable (rawCapRead J (T n-R) v):=Measurable.of_eval (fun _=>eval_meas J _)
    exact (measurableSet_le (by fun_prop) (ml.comp ((measurable_fst.comp measurable_fst).prodMk (ll.comp measurable_snd)))).inter
      ((measurableSet_le (by fun_prop) (mr.comp ((measurable_fst.comp measurable_fst).prodMk (rr.comp measurable_snd)))).inter (am.preimage measurable_snd))
  change ((ν.prod V).prod P).real (F n)=_
  rw [finite_real_prod_sections _ _ me]
  have C:Integrable (fun z:X×(ℝ×ℝ)=>P.real (Prod.mk z ⁻¹' F n)) (ν.prod V):=by
    apply (integrable_const (1:ℝ)).mono (measurable_measure_prodMk_left me).ennreal_toReal.aestronglyMeasurable
    apply ae_of_all;intro z
    change ‖P.real (Prod.mk z ⁻¹' F n)‖≤‖(1:ℝ)‖
    rw [Real.norm_of_nonneg measureReal_nonneg,Real.norm_of_nonneg zero_le_one]
    exact measureReal_le_one
  rw [integral_prod _ C]
  apply integral_congr_ae;apply ae_of_all;intro x
  let S:Set ((ℝ×ℝ)×Ω):={z|z.1.1≤f x z.2 ∧ z.1.2≤g x z.2 ∧ z.2∈A n}
  have sm:MeasurableSet S:=(measurableSet_le (by fun_prop) ((fM x).comp measurable_snd)).inter
        ((measurableSet_le (by fun_prop) ((gM x).comp measurable_snd)).inter (am.preimage measurable_snd))
  change (∫y,P.real (Prod.mk y ⁻¹' S) ∂V)=∫w in A n,f x w*g x w ∂P
  rw [←finite_real_prod_sections V P sm]
  have sw:MeasurePreserving Prod.swap (P.prod V) (V.prod P):=Measure.measurePreserving_swap
  rw [←sw.measureReal_preimage sm.nullMeasurableSet,finite_real_prod_sections P V (sm.preimage measurable_swap),
     ←integral_indicator am]
  apply integral_congr_ae;apply ae_of_all;intro w
  change V.real (Prod.mk w ⁻¹' (Prod.swap ⁻¹' S)) = _
  by_cases hw:w∈A n
  · rw [indicator_of_mem hw]
    have eq:Prod.mk w ⁻¹' (Prod.swap ⁻¹' S)={z:ℝ×ℝ|z.1≤f x w ∧ z.2≤g x w}:=by ext y;simp [S,hw]
    rw [eq];exact two_threshold_price _ _ (bl _).1 (bl _).2 (br _).1 (br _).2
  · rw [indicator_of_notMem hw]
    have eq:Prod.mk w ⁻¹' (Prod.swap ⁻¹' S)=∅:=by ext y;simp [S,hw]
    rw [eq,measureReal_empty]

#print axioms actual_positive_observable_limit
end KiwiLean.R007.Gaussian
