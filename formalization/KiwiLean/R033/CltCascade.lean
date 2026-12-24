import KiwiLean.R033.CltReplacement
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
/-! An actual n-letter Lindeberg replacement for arbitrary atomic real
laws. The independence is built into convolution; the one-letter error
is charged just once per letter. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal MeasureTheory
def iidSumLaw (ν:Measure ℝ):ℕ→Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => ν ∗ iidSumLaw ν n
instance iidSumLaw_prob (ν:Measure ℝ) [IsProbabilityMeasure ν] (n:ℕ):IsProbabilityMeasure (iidSumLaw ν n):=by
  induction n with
  | zero=>change IsProbabilityMeasure (Measure.dirac (0:ℝ));infer_instance
  | succ n ih=>let _:=ih;change IsProbabilityMeasure (ν ∗ iidSumLaw ν n);infer_instance

def stepAvg (ν:Measure ℝ) (x v:ℝ):ℝ:=∫z,smoothStep (x+v*z) ∂ν
theorem averaged_convolution (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x v:ℝ):stepAvg (μ ∗ ν) x v=(∫z,stepAvg ν (x+v*z) v ∂μ) ∧
      Integrable (fun z=>stepAvg ν (x+v*z) v) μ:=by
  let f:=fun p:ℝ×ℝ=>smoothStep (x+v*p.1+v*p.2)
  have hc:Continuous f:=smoothStep_continuous.comp ((continuous_const.add
    (continuous_const.mul continuous_fst)).add (continuous_const.mul continuous_snd))
  have hi:Integrable f (μ.prod ν):=Integrable.mono' (integrable_const 1) hc.aestronglyMeasurable
    (ae_of_all _ (fun p=>by rw [Real.norm_eq_abs,abs_of_nonneg (smoothStep_bounds _).1];exact (smoothStep_bounds _).2))
  refine ⟨?_,hi.integral_prod_left⟩
  unfold stepAvg
  have sm:Continuous (fun z:ℝ=>smoothStep (x+v*z)):=smoothStep_continuous.comp (show Continuous (fun z:ℝ=>x+v*z) by fun_prop)
  rw [Measure.conv,integral_map (by fun_prop) sm.aestronglyMeasurable]
  calc
    _ = ∫p,f p ∂(μ.prod ν):=by apply integral_congr_ae;filter_upwards with p;unfold f;congr 1;ring
    _ = _ := integral_prod _ hi

theorem contraction_of_common_letter (μ ν ρ:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (v e:ℝ) (H:∀x,|stepAvg ν x v-stepAvg ρ x v|≤e) (x:ℝ):
    |stepAvg (μ ∗ ν) x v-stepAvg (μ ∗ ρ) x v|≤e:=by
  obtain ⟨E,i⟩:=averaged_convolution μ ν x v
  obtain ⟨F,j⟩:=averaged_convolution μ ρ x v
  rw [E,F,←integral_sub i j]
  exact abs_integral_le_integral_abs.trans ((integral_mono (i.sub j).abs (integrable_const e)
    (fun z=>H (x+v*z))).trans_eq (by simp))

theorem replace_iid_steps (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (v e:ℝ) (H:∀x,|stepAvg μ x v-stepAvg ν x v|≤e) (n:ℕ) (x:ℝ):
    |stepAvg (iidSumLaw μ n) x v-stepAvg (iidSumLaw ν n) x v|≤(n:ℝ)*e:=by
  induction n generalizing x with
  | zero=>simp [iidSumLaw]
  | succ n ih=>
    change |stepAvg (μ ∗ iidSumLaw μ n) x v-stepAvg (ν ∗ iidSumLaw ν n) x v|≤_
    have a:=contraction_of_common_letter (iidSumLaw μ n) μ ν v e H x
    rw [Measure.conv_comm (iidSumLaw μ n) μ,Measure.conv_comm (iidSumLaw μ n) ν] at a
    have b:=contraction_of_common_letter ν (iidSumLaw μ n) (iidSumLaw ν n) v ((n:ℝ)*e) ih x
    calc
      _ ≤ |stepAvg (μ ∗ iidSumLaw μ n) x v-stepAvg (ν ∗ iidSumLaw μ n) x v|+
          |stepAvg (ν ∗ iidSumLaw μ n) x v-stepAvg (ν ∗ iidSumLaw ν n) x v|:=abs_sub_le _ _ _
      _ ≤ _ :=by rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*e)];exact add_le_add a b
#print axioms replace_iid_steps
end KiwiLean.R033
