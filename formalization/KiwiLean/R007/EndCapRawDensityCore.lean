import KiwiLean.R007.ActualEndCapSectionCore
import KiwiLean.R007.EndCapProductTest
import KiwiLean.R007.EndCapRawBudget
import KiwiLean.R007.AbsoluteLocalBound
/-! Genuine joint domination for the *two* whole raw endpoint packets
under the full surviving law, including arbitrary horizon-dependent joint
sets of the two ends. There is no assumption of independence under survival. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem endcap_density_of_section {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (n:ℕ)
    (price:∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀ {T:ℝ},1≤T→∀{ι κ:Type} [Countable ι]
    (t k:ι→ℝ) (u:κ→Driving), (∀ i,t i∈Icc 0 T)→(∀ i,0≤k i)→(∀i,sheetSupported (capSupport T n) (u i))→
    let tm:=fun i:CenterIndex t T n=>t i.val
    let km:=fun i:CenterIndex t T n=>k i.val
    let R:=sheetRead J (fun i=>packetLoad n (T-n) (tm i))
    ∀ x:((κ⊕Bool)→ℝ),(P.map R).real (Prod.mk x ⁻¹' capTest T n tm km) ≤
      B*(1+exp (n/2:ℝ)*capRadius x)^α*P.real {w|∀i,J (interior T (t i)) w≤k i}) :
    ∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀ {T:ℝ},1≤T→∀{ι κ:Type} [Countable ι]
    (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T)→(∀i,0≤k i)→(∀i,sheetSupported (capSupport T n) (u i))→
    let L:=sheetRead J (capArgs T n u)
    let A:={w|∀i,J (interior T (t i)) w≤k i}
    ∀S:Set ((κ⊕Bool)→ℝ),MeasurableSet S→ P ((L ⁻¹' S)∩A) ≤
      (∫⁻x in S, ENNReal.ofReal (B*(1+2*exp (n/2:ℝ)*(2+|x (.inr false)|+|x (.inr true)|))^α) ∂P.map L)*P A := by
  obtain ⟨B,α,bp,ap,G⟩:=price
  refine ⟨B,α,bp,ap,?_⟩
  intro T hT ι κ _ t k u ht hk hu L A S mS
  let tm:=fun i:CenterIndex t T n=>t i.val
  let km:=fun i:CenterIndex t T n=>k i.val
  let R:=sheetRead J (fun i=>packetLoad n (T-n) (tm i))
  let μ:=P.map L;let ν:=P.map R
  have ml:Measurable L:=Measurable.of_eval (fun _=>eval_meas J _)
  have mr:Measurable R:=Measurable.of_eval (fun _=>eval_meas J _)
  have : IsProbabilityMeasure μ:=(Measure.isProbabilityMeasure_map_iff ml.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff mr.aemeasurable).2 inferInstance
  let E:=@capTest (CenterIndex t T n) κ T n tm km
  let f:=fun x:((κ⊕Bool)→ℝ)=>B*(1+2*exp (n/2:ℝ)*(2+|x (.inr false)|+|x (.inr true)|))^α
  have wp(x):0≤f x:=by dsimp [f];positivity
  have bound(x):ν (Prod.mk x ⁻¹' E)≤ENNReal.ofReal (f x)*P A:=by
    have H:=G hT t k u ht hk hu x
    have v:exp (n/2:ℝ)*capRadius x≤2*exp (n/2:ℝ)*(2+|x (.inr false)|+|x (.inr true)|):=by
      dsimp [capRadius];nlinarith only [mul_nonneg (exp_pos (n/2:ℝ)).le (abs_nonneg (x (.inr false))),
        mul_nonneg (exp_pos (n/2:ℝ)).le (abs_nonneg (x (.inr true)))]
    have vv:B*(1+exp (n/2:ℝ)*capRadius x)^α≤f x:=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by dsimp [capRadius];positivity) (add_le_add le_rfl v) ap) bp.le
    have Q:=ENNReal.ofReal_le_ofReal (H.trans (mul_le_mul_of_nonneg_right vv ENNReal.toReal_nonneg))
    change ENNReal.ofReal (ν.real (Prod.mk x ⁻¹' E)) ≤ ENNReal.ofReal (f x * P.real A) at Q
    rwa [ofReal_measureReal (measure_ne_top ν _),ENNReal.ofReal_mul (wp x),ofReal_measureReal (measure_ne_top P _)] at Q
  have eq:=marked_cap_test_law (J:=J) law (Nat.cast_nonneg n) tm km u (fun i=>center_index_mem t ht i) hu mS
  have H:=absolute_local_bound (μ:=μ) (ν:=ν) (A:=E) (measurable_cap_test T n tm km) (measure_ne_top P A) bound S mS
  exact ((measure_mono (show (L ⁻¹' S)∩A⊆(L ⁻¹' S)∩{w|∀i:CenterIndex t T n,J (interior T (tm i)) w≤km i}
    from fun _ z=>⟨z.1,fun i=>z.2 i.val⟩)).trans_eq eq).trans H
#print axioms endcap_density_of_section
end KiwiLean.R007.Gaussian
