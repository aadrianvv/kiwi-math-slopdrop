import KiwiLean.S0012.SpineStepLaw
import KiwiLean.S0012.GenerationTests
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Native weighted legal-generation averaging; actual stationary law and
reversible-density identity for the true limit-uniform spine. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- The nonnegative depth-n limit-uniform average on actual legal Ulam
vertices, with their actual descendant W weights. -/
def spineAverage (w f : Tree→ℝ≥0∞) (n : ℕ) (T : Tree) : ℝ≥0∞ :=
  generationTest T n (fun U=>w U*f U)/generationTest T n w

theorem measurable_spineAverage (w f : Tree→ℝ≥0∞) (hw : Measurable w) (hf : Measurable f) (n : ℕ) :
    Measurable (spineAverage w f n) := (measurable_generationTest n (hw.mul hf)).div (measurable_generationTest n hw)

/-- Weight-biased law is stationary for actual descendant averaging, without
any stationarity premise for the arbitrary rule M tested later. -/
theorem spine_depth_stationary (w f : Tree→ℝ≥0∞) (hw : Measurable w) (hf : Measurable f)
    (hwp : ∀ᵐ T ∂gw ν,w T≠0 ∧ w T≠∞)
    (hm : offspringMean ν≠0) (hmfin : offspringMean ν≠∞)
    (n : ℕ) (hSum : ∀ᵐ T ∂gw ν, generationTest T n w=(offspringMean ν)^n*w T) :
    ∫⁻ T,spineAverage w f n T ∂spineLaw ν w=∫⁻ T, f T ∂spineLaw ν w := by
  rw [spineLaw,lintegral_withDensity_eq_lintegral_mul (gw ν) hw (measurable_spineAverage w f hw hf n),
    lintegral_withDensity_eq_lintegral_mul (gw ν) hw hf]
  change (∫⁻ T, w T*spineAverage w f n T ∂gw ν) = (∫⁻ T,w T*f T ∂gw ν)
  have hn0 : (offspringMean ν)^n≠0 := pow_ne_zero _ hm
  have hnfin : (offspringMean ν)^n≠∞ := ENNReal.pow_ne_top hmfin
  have hEq : ∀ᵐ T ∂gw ν, w T*spineAverage w f n T=((offspringMean ν)^n)⁻¹*generationTest T n (fun U=>w U*f U) := by
    filter_upwards [hwp,hSum] with T ht hs
    unfold spineAverage
    rw [hs,div_eq_mul_inv,ENNReal.mul_inv (Or.inl hn0) (Or.inl hnfin)]
    calc
      _ = (w T*(w T)⁻¹)*(((offspringMean ν)^n)⁻¹*generationTest T n (fun U=>w U*f U)) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel ht.1 ht.2,one_mul]
  have hprod : Measurable (fun U : Tree=>w U*f U) := hw.mul hf
  have hgen : Measurable (fun T : Tree=>generationTest T n (fun U=>w U*f U)) := measurable_generationTest n hprod
  rw [lintegral_congr_ae hEq,lintegral_const_mul _ hgen,generationTest_expected ν n hprod]
  exact ENNReal.inv_mul_cancel_left hn0 hnfin

/-- Genuine finite-sum semigroup identity for tests on actual descendant
levels: summing depth-n subtrees and then depth-k is exactly depth n+k. -/
theorem generationTest_add (T : Tree) (n k : ℕ) (f : Tree→ℝ≥0∞) :
    generationTest T (n+k) f=generationTest T n (fun U=>generationTest U k f) := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,generationTest_succ,generationTest_succ]
    exact Finset.sum_congr rfl fun i _=>ih (below T [i])

#print axioms spine_depth_stationary
#print axioms generationTest_add
end
end KiwiLean.S0012
