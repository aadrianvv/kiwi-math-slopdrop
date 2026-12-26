import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! The previous occupied time of a continuous process is measurable for
the *past* coordinates. Thus the last-inspection factor can be pulled
through conditional expectation, with no strong Markov or future
segment independence assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal
variable {Ω M:Type*} [TopologicalSpace M] [PseudoMetrizableSpace M]
  [MeasurableSpace M] [BorelSpace M]

theorem measurable_past_occupation [m:MeasurableSpace Ω] {T:ℝ} (t0:0≤T)
    (X:Ω→ℝ→M) (cont:∀ω,Continuous (X ω)) (past:∀s∈Icc (0:ℝ) T, Measurable fun ω=>X ω s)
    (U:Set M) (um:MeasurableSet U) :
    Measurable fun ω=>∫s in Icc (0:ℝ) T,U.indicator (fun _:M=>(1:ℝ)) (X ω s) := by
  let c:=fun s:ℝ=>max 0 (min s T)
  have hc:Continuous c:=continuous_const.max (continuous_id.min continuous_const)
  have bounds (s:ℝ):c s∈Icc 0 T:=⟨le_max_left _ _,max_le t0 (min_le_right _ _)⟩
  have observed:Measurable (Function.uncurry (fun s:ℝ=>fun ω:Ω=>X ω (c s))):=
    measurable_uncurry_of_continuous_of_measurable (fun ω=>(cont ω).comp hc) (fun s=>past _ (bounds s))
  have read:Measurable (U.indicator (fun _:M=>(1:ℝ))) := measurable_const.indicator um
  have smooth:=((read.comp observed).stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Icc 0 T))).measurable
  convert smooth using 1
  funext ω
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have atc:c s=s:=by dsimp only [c]; rw [min_eq_left hs.2,max_eq_right hs.1]
  change U.indicator _ (X ω s)=U.indicator _ (X ω (c s))
  rw [atc]

theorem bounded_past_markov_read {m m₀:MeasurableSpace Ω} {μ:@Measure Ω m₀} [IsFiniteMeasure μ]
    (hm:m≤m₀) {W F K:Ω→ℝ} (past:StronglyMeasurable[m] W)
    (fi:Integrable F μ) (wi:Integrable (W*F) μ) (law:μ[F|m]=ᵐ[μ] K):
    (∫ω,W ω*F ω ∂μ)=∫ω,W ω*K ω ∂μ := by
  have pull:=condExp_mul_of_stronglyMeasurable_left past wi fi
  calc
    _ = ∫ω,(μ[W*F|m]) ω ∂μ := (integral_condExp hm).symm
    _ = _ := integral_congr_ae (pull.trans (law.mono (fun x hx=>by simp only [Pi.mul_apply,hx])))

#print axioms measurable_past_occupation
#print axioms bounded_past_markov_read
end KiwiLean.S0003
