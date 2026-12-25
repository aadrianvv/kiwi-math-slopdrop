import KiwiLean.R007.AllRawEndpointIndependence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! An arbitrary independent randomizer may be used by both compact endpoint
tests, even through discontinuous decoding kernels.  Integrate a bounded
section LIMIT, not a purported independent conditional distribution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem finite_real_prod_sections {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (ν:Measure X)(μ:Measure Y)[IsFiniteMeasure ν][IsFiniteMeasure μ]{E:Set (X×Y)}
    (mE:MeasurableSet E):
    (ν.prod μ).real E=∫x,μ.real (Prod.mk x ⁻¹' E) ∂ν:=by
  change ((ν.prod μ) E).toReal=∫x,(μ (Prod.mk x ⁻¹' E)).toReal ∂ν
  rw [Measure.prod_apply mE,integral_toReal (measurable_measure_prodMk_left mE).aemeasurable
    (ae_of_all _ (fun x=>measure_lt_top μ (Prod.mk x ⁻¹' E)))]

theorem actual_randomized_endpoint_limits {Ω X:Type}[MeasurableSpace Ω][MeasurableSpace X]
    {P:Measure Ω}[IsProbabilityMeasure P](ν:Measure X)[IsProbabilityMeasure ν]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {R D η:ℝ}(hD:0≤D)(hη:0<η){α β:Type}[Countable α][Countable β]
    (u:α→Driving)(v:β→Driving)(su:∀i,sheetSupported (Ioc 0 R) (u i))
    (sv:∀i,sheetSupported (Ioc 0 R) (v i))
    {A:Set (X×(α→ℝ))}{B:Set (X×(β→ℝ))}(mA:MeasurableSet A)(mB:MeasurableSet B)
    (T:ℕ→ℝ)(hT:Tendsto T atTop atTop):
    let E:=fun n=>{z:X×Ω|(z.1,rawCapRead J 0 u z.2)∈A ∧
                           (z.1,rawCapRead J (T n-R) v z.2)∈B ∧
        ∀q:ℚ,J (interior (T n) (grid (T n) q)) z.2≤softProfile (T n) D η (grid (T n) q)}
    ∃ c:ℝ,Tendsto (fun n=>(ν.prod P).real (E n)/softMass P J (T n) D η) atTop (𝓝 c):=by
  intro E
  let Z:=fun n=>softMass P J (T n) D η
  let f:=fun (n:ℕ)(x:X)=>P.real (Prod.mk x ⁻¹' E n)/Z n
  have Emeas(n:ℕ):MeasurableSet (E n):=by
    let l:Ω→α→ℝ:=rawCapRead J 0 u
    let r:Ω→β→ℝ:=rawCapRead J (T n-R) v
    have lm:Measurable l:=Measurable.of_eval (fun _=>eval_meas J _)
    have rm:Measurable r:=Measurable.of_eval (fun _=>eval_meas J _)
    have lp:Measurable (fun z:X×Ω=>(z.1,l z.2)):=measurable_fst.prodMk (lm.comp measurable_snd)
    have rp:Measurable (fun z:X×Ω=>(z.1,r z.2)):=measurable_fst.prodMk (rm.comp measurable_snd)
    have Q:MeasurableSet {z:X×Ω|∀q:ℚ,J (interior (T n) (grid (T n) q)) z.2≤softProfile (T n) D η (grid (T n) q)}:=by
      simp only [ofPred_forall];exact MeasurableSet.iInter fun q=>measurableSet_le ((eval_meas J _).comp measurable_snd) measurable_const
    exact (mA.preimage lp).inter ((mB.preimage rp).inter Q)
  have fmeas(n:ℕ):Measurable (f n):=((measurable_measure_prodMk_left (ν:=P) (Emeas n)).ennreal_toReal).div_const _
  have bound(n:ℕ)(x:X):‖f n x‖≤(1:ℝ):=by
    have w0:0≤Z n:=ENNReal.toReal_nonneg
    have w1:P.real (Prod.mk x ⁻¹' E n)≤Z n:=measureReal_mono (fun _ h=>h.2.2) (measure_ne_top P _)
    change ‖P.real (Prod.mk x ⁻¹' E n)/Z n‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (show 0≤P.real (Prod.mk x ⁻¹' E n) from measureReal_nonneg) w0)]
    by_cases zero:Z n=0
    · simp [zero]
    · exact (div_le_one (lt_of_le_of_ne w0 (Ne.symm zero))).mpr w1
  have lim(x:X):∃c:ℝ,Tendsto (fun n=>f n x) atTop (𝓝 c):=by
    obtain ⟨l,r,_,_,V⟩:=actual_raw_endpoint_independence law hD hη u v su sv
      (mA.preimage (measurable_prodMk_left (x:=x))) (mB.preimage (measurable_prodMk_left (x:=x)))
    use l*r
    apply (V.comp hT).congr
    intro n
    change P.real (rawMarkedSoft J (T n) R D η u v _ _)/_=_
    congr 2
    ext w
    simp [rawMarkedSoft,optionalRaw,rawEndpointMark,E,and_assoc]
  choose c hc using lim
  refine ⟨∫x,c x ∂ν,?_⟩
  apply (tendsto_integral_of_dominated_convergence (fun _:X=>(1:ℝ))
    (fun n=>(fmeas n).aestronglyMeasurable) (integrable_const _) (fun n=>ae_of_all _ (bound n)) (ae_of_all _ hc)).congr
  intro n
  rw [finite_real_prod_sections ν P (Emeas n)]
  unfold f Z
  rw [integral_div]

#print axioms actual_randomized_endpoint_limits
end KiwiLean.R007.Gaussian
