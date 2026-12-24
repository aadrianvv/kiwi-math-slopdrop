import KiwiLean.R007.EndCapRawMoments
/-! An arbitrary Borel set of the JOINT raw end records has conditional
probability at most K times the square root of its ordinary probability.
The proof is unnormalized and remains true for a null baseline event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal
theorem two_cap_event_price {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (n:ℕ):∃ K:ℝ≥0∞,K≠⊤ ∧ ∀ {T:ℝ},1≤T→∀{ι κ:Type} [Countable ι]
    (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T)→(∀i,0≤k i)→(∀i,sheetSupported (capSupport T n) (u i))→
    let L:=sheetRead J (capArgs T n u)
    let A:={w|∀i,J (interior T (t i)) w≤k i}
    ∀S:Set ((κ⊕Bool)→ℝ),MeasurableSet S→P ((L ⁻¹' S)∩A)≤P A*K*(P (L ⁻¹' S))^(1/(2:ℝ)) := by
  obtain ⟨K,fin,G⟩:=actual_endcap_raw_moments (J:=J) law n
  refine ⟨K,fin,?_⟩
  intro T hT ι κ _ t k u ht hk hu L A S ms
  let F:=S.indicator (1:((κ⊕Bool)→ℝ)→ℝ≥0∞)
  have m:Measurable F:=measurable_const.indicator ms
  have one: (fun x=>(F x)^(2:ℝ))=F:=by
    funext x;by_cases b:x∈S <;> simp [F,b]
  have H:=G hT t k u ht hk hu F m
  rw [one] at H
  have ml:Measurable L:=Measurable.of_eval (fun _=>eval_meas J _)
  change (∫⁻x,S.indicator 1 x ∂(P.restrict A).map L) ≤ P A*K*((∫⁻x,S.indicator 1 x ∂P.map L)^(1/(2:ℝ))) at H
  simpa only [lintegral_indicator_one ms,Measure.map_apply ml ms,Measure.restrict_apply (ml ms)] using H
#print axioms two_cap_event_price
end KiwiLean.R007.Gaussian
