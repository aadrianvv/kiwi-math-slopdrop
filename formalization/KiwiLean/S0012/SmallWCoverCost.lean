import KiwiLean.S0012.SmallWDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The genuine annealed small-weight cone count yields summable actual
Hausdorff cover costs almost surely. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem ae_smallW_cover_cost (w : Tree→ℝ) (hw : Measurable w)
    (m a γ d : ℝ) (hm : 1<m) (_ha : 0<a) (_hγ : 0<γ) (hd : Real.log m-γ<d)
    (hmean : offspringMean ν=ENNReal.ofReal m)
    (hTail : ∀ᶠ n : ℕ in atTop, weightCDF ν w (Real.exp (-a*(n:ℝ)))≤Real.exp (-γ*(n:ℝ))) :
    ∀ᵐ T ∂gw ν, (∑' n : ℕ, ENNReal.ofReal (((smallWeightVertices T n w (Real.exp (-a*(n:ℝ)))).card:ℝ)*Real.exp (-d*(n:ℝ))))≠∞ := by
  let F (n : ℕ) (T : Tree) := ENNReal.ofReal (((smallWeightVertices T n w (Real.exp (-a*(n:ℝ)))).card:ℝ)*Real.exp (-d*(n:ℝ)))
  let A (n : ℕ) : Set Tree := {T|w T≤Real.exp (-a*(n:ℝ))}
  let P:=gw ν
  let c:=d-Real.log m+γ
  have hc : 0<c := by dsimp [c]; linarith
  have hm0 : 0<m := zero_lt_one.trans hm
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le hw measurable_const
  have hE (n : ℕ) (T : Tree) : F n T=generationTest T n ((A n).indicator (fun _=>1))*ENNReal.ofReal (Real.exp (-d*(n:ℝ))) := by
    unfold F
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,smallWeightCard_eq_test]
  have hF (n : ℕ) : Measurable (F n) := by
    rw [show F n=(fun T=>generationTest T n ((A n).indicator (fun _=>1))*ENNReal.ofReal (Real.exp (-d*(n:ℝ)))) from funext (hE n)]
    exact (measurable_generationTest n (measurable_const.indicator (hA n))).mul measurable_const
  have hMean (n : ℕ) : (∫⁻ T,F n T ∂P)=(ENNReal.ofReal m)^n*P (A n)*ENNReal.ofReal (Real.exp (-d*(n:ℝ))) := by
    simp_rw [hE n]
    rw [lintegral_mul_const _ (measurable_generationTest n (measurable_const.indicator (hA n))),
      generationTest_expected ν n (measurable_const.indicator (hA n)),hmean,
      lintegral_indicator (hA n),lintegral_const,Measure.restrict_apply_univ,one_mul]
  have hFin (n : ℕ) : (∫⁻ T,F n T ∂P)≠∞ := by
    rw [hMean]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (measure_ne_top P _)) ENNReal.ofReal_ne_top
  have hDecay : ∀ᶠ n : ℕ in atTop,(∫⁻ T,F n T ∂P).toReal≤Real.exp (-c*(n:ℝ)) := by
    filter_upwards [hTail] with n hn
    rw [hMean,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hm0.le,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    have H : (P (A n)).toReal≤Real.exp (-γ*(n:ℝ)) := hn
    calc
      _ ≤ m^n*Real.exp (-γ*(n:ℝ))*Real.exp (-d*(n:ℝ)) := by gcongr
      _ = _ := by
        rw [←Real.exp_log hm0,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
        congr 1; dsimp [c]; ring
  have hSum : Summable (fun n : ℕ=>(∫⁻ T,F n T ∂P).toReal) := by
    have H := summable_geometric_of_lt_one (Real.exp_nonneg (-c)) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
    apply H.of_norm_bounded_eventually_nat
    filter_upwards [hDecay] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,←Real.exp_nat_mul]
    convert hn using 1
    ring
  have hsumFin : ∫⁻ T,∑' n,F n T ∂P ≠ ∞ := by
    rw [lintegral_tsum (fun n=>(hF n).aemeasurable)]
    have E : (fun n=>∫⁻ T,F n T ∂P)=fun n=>ENNReal.ofReal (∫⁻ T,F n T ∂P).toReal := funext fun n=>(ENNReal.ofReal_toReal (hFin n)).symm
    rw [E,←ENNReal.ofReal_tsum_of_nonneg (fun _=>ENNReal.toReal_nonneg) hSum]
    exact ENNReal.ofReal_ne_top
  exact (ae_lt_top (Measurable.tsum hF) hsumFin).mono fun _ h=>h.ne

#print axioms ae_smallW_cover_cost
end
end KiwiLean.S0012
