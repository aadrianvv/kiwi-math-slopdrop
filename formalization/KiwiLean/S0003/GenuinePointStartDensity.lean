import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! Genuine deterministic initial points: an L² smoothing estimate holding
at volume-almost-every start, plus the *ordinary* Feller version and full
volume support, forces every fixed-time transition law to be absolutely
continuous with respect to the original volume. No heat kernel is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem finite_test_smoothing_ac {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (κ ν:Measure X) [IsFiniteMeasure κ] [IsFiniteMeasure ν] [Measure.InnerRegular κ] {C:ℝ}
    (read:∀f:X→ℝ,Continuous f → (∀x,f x∈Icc (0:ℝ) 1) →
      (∫x,f x ∂κ)^2 ≤ C*(∫x,f x ∂ν)) : κ ≪ ν := by
  have closed (K:Set X) (kc:IsClosed K): (κ.real K)^2≤C*(ν.real K):=by
    let δ:=fun n:ℕ=>(1:ℝ)/(n+1)
    have δp(n:ℕ):0<δ n:=by dsimp only [δ];positivity
    let f:=fun n:ℕ=>fun x:X=>(thickenedIndicator (δp n) K x:ℝ)
    have tend (m:Measure X) [IsFiniteMeasure m]:
        Tendsto (fun n=>∫x,f n x ∂m) atTop (𝓝 (m.real K)):=
      tendsto_integral_thickenedIndicator_of_isClosed m kc δp tendsto_one_div_add_atTop_nhds_zero_nat
    apply le_of_tendsto_of_tendsto' ((tend κ).pow 2) ((tend ν).const_mul C)
    intro n
    apply read
    · exact NNReal.continuous_coe.comp (thickenedIndicator (δp n) K).continuous
    · intro x
      exact ⟨(thickenedIndicator (δp n) K x).coe_nonneg,by exact_mod_cast thickenedIndicator_le_one (δp n) K x⟩
  intro S nz
  let T:=toMeasurable ν S
  have zt:ν T=0:=(measure_toMeasurable _).trans nz
  have tk:κ T=0:=by
    rw [(measurableSet_toMeasurable ν S).measure_eq_iSup_isCompact κ]
    apply le_antisymm _ bot_le
    refine iSup_le (fun K=>iSup_le (fun hs=>iSup_le (fun hk=>?_)))
    have n0:ν K=0:=measure_mono_null hs zt
    have le:=closed K hk.isClosed
    have rz:ν.real K=0:=by simp only [Measure.real_def,n0,ENNReal.toReal_zero]
    rw [rz,mul_zero] at le
    exact le_of_eq ((measureReal_eq_zero_iff (measure_ne_top κ K)).mp (by nlinarith [sq_nonneg (κ.real K)]))
  exact measure_mono_null (subset_toMeasurable ν S) tk

theorem every_feller_point_has_density {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν:Measure X) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (κ:X→Measure X) [∀x,IsFiniteMeasure (κ x)] [∀x,Measure.InnerRegular (κ x)]
    (feller:∀f:X→ℝ,Continuous f → (∀x,f x∈Icc (0:ℝ) 1) → Continuous (fun x=>∫y,f y ∂κ x))
    {C:ℝ} (read:∀f:X→ℝ,Continuous f → (∀x,f x∈Icc (0:ℝ) 1) →
      ∀ᵐx ∂ν,(∫y,f y ∂κ x)^2 ≤ C*(∫y,f y ∂ν)) (x:X) : κ x ≪ ν := by
  apply finite_test_smoothing_ac (κ x) ν (C:=C)
  intro f fc fr
  let F:=fun z:X=>(∫y,f y ∂κ z)^2
  have dense:Dense {z|F z≤C*(∫y,f y ∂ν)}:=Measure.dense_of_ae (μ:=ν) (read f fc fr)
  have shut:IsClosed {z|F z≤C*(∫y,f y ∂ν)}:=isClosed_le ((feller f fc fr).pow 2) continuous_const
  have e:=dense.closure_eq
  rw [shut.closure_eq] at e
  exact show x∈{z|F z≤C*(∫y,f y ∂ν)} from e.symm ▸ mem_univ x

#print axioms finite_test_smoothing_ac
#print axioms every_feller_point_has_density
end KiwiLean.S0003
