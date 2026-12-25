import KiwiLean.R007.ExactModalPooledNumerator
/-! Average the conditional paired-bin price divided by the TRUE
pre-size sign probability. Unlike the genuine sharp coefficient
transfer, this auxiliary limit has no assumption on that probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT
open scoped ENNReal NNReal Topology
def rawPair (n d:ℕ):ℝ:=jointAtom (temperature_pos n) d n+jointAtom (temperature_pos n) d (n+1)
def trueSign (n d:ℕ):ℝ:=signPrice (temperature_pos n) d
theorem trueSign_pos (n d:ℕ):0<trueSign n d:=ENNReal.toReal_pos (all_signs_nonzero _ _) (measure_ne_top _ _)
theorem rawPair_nonneg (n d:ℕ):0≤rawPair n d:=add_nonneg measureReal_nonneg measureReal_nonneg
def innerBand (ε:ℝ)(n:ℕ):Set ℕ:=(offMacro ε (temperature n))ᶜ
def conditionalRatio (ε:ℝ)(n d:ℕ):ℝ:=(innerBand ε n).indicator
    (fun s=>originalScale n*(rawPair n s/trueSign n s)) d
theorem conditionalRatio_nonneg (ε:ℝ)(n d:ℕ):0≤conditionalRatio ε n d:=by
  classical
  by_cases h:d∈innerBand ε n
  · rw[conditionalRatio,indicator_of_mem h];exact mul_nonneg (scale_pos_of_integer _).le (div_nonneg (rawPair_nonneg ..) (trueSign_pos ..).le)
  · rw[conditionalRatio,indicator_of_notMem h]
theorem conditionalRatio_cap {ε:ℝ}(half:ε≤b/2):∃A:ℝ,0<A ∧ ∀ᶠ n in atTop,∀d,conditionalRatio ε n d≤A:=by
  classical
  have bp:0<b:=Real.log_pos (by norm_num)
  obtain ⟨A,ap,cap⟩:=macroscopic_rare_pair_cap temperature temperature_pos temperature_large bp
  refine ⟨A,ap,?_⟩
  filter_upwards [cap] with n cn
  intro d
  by_cases h:d∈innerBand ε n
  · have R:=((inside_macro_iff (temperature_pos n) ε d).mp h)
    have low:b/2*temperature n<d:=(lt_div_iff₀ (temperature_pos n)).mp (by linarith only[(abs_lt.mp R).1,half])
    rw [conditionalRatio,indicator_of_mem h,←mul_div_assoc]
    exact (div_le_iff₀ (trueSign_pos n d)).mpr (cn d low n)
  · rw [conditionalRatio,indicator_of_notMem h];exact ap.le

def relativeMixture (ε:ℝ)(n:ℕ):ℝ:=∑'d:ℕ,(sideLaw (originalTilt n)).real {d}*conditionalRatio ε n d

theorem actual_relative_mixture {ε:ℝ}(ep:0<ε)(half:ε≤b/2):
    Tendsto (relativeMixture ε) atTop (𝓝 (2*normalizerPrice)):=by
  classical
  obtain ⟨_,_,cap⟩:=conditionalRatio_cap half
  have fc (x:ℝ):Tendsto (fun n=>conditionalRatio ε n (indexedSide (temperature n) x)) atTop (𝓝 (2*conditionalPrice x)):=by
    let d:=fun n=>indexedSide (temperature n) x
    have L:=indexedSide_loc temperature temperature_pos temperature_large x
    have R:=macroscopic_side_of_loc temperature temperature_pos temperature_large d L
    apply (actual_central_rare_area_pair d L).congr'
    filter_upwards [Metric.tendsto_nhds.mp R ε ep] with n close
    have yes:d n∈innerBand ε n:=(inside_macro_iff (temperature_pos n) ε _).mpr (by simpa only[Real.dist_eq] using close)
    rw [conditionalRatio,indicator_of_mem yes];rfl
  have G:=central_observable_mixture (conditionalRatio ε) (fun x=>2*conditionalPrice x) (conditionalRatio_nonneg ε) cap fc
  have val:(∫x:ℝ,sideDensity x*(2*conditionalPrice x))=2*normalizerPrice:=by
    unfold normalizerPrice;rw[←integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x=>by ring)
  unfold relativeMixture
  simpa only [val] using G
#print axioms actual_relative_mixture
end KiwiLean.R007.BlockFourier.Temperature

