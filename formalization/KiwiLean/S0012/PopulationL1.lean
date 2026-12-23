import KiwiLean.S0012.PopulationMean
import KiwiLean.S0012.PopulationConvergence
import KiwiLean.S0012.PositiveSmoothing
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A summable annealed L¹ innovation bound certifies the literal GW
population limit, normalized with mean one and positive on every
descendant almost surely. No martingale convergence theorem is assumed. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

/-- A summable L¹ increment bound preserves the mean, rather than merely
yielding a nonnegative a.s. limit with possible loss of mass. -/
theorem popLimit_mean_of_increments (ν : Measure ℕ) [IsProbabilityMeasure ν] (m : ℝ)
    (hI : ∀ n, Integrable (increment m n) (gw ν))
    (hs : Summable (fun n => ∫ T, ‖increment m n T‖ ∂gw ν))
    (hzero : ∀ n, ∫ T, increment m n T ∂gw ν = 0)
    (hint : Integrable (fun T => ∑' n, increment m n T) (gw ν)) :
    ∫ T, popLimit m T ∂gw ν = 1 := by
  rw [show (fun T => popLimit m T) = (fun _ : Tree => (1:ℝ))+(fun T => ∑' n, increment m n T) from rfl,
    integral_add (integrable_const _) hint,← integral_tsum_of_summable_integral_norm hI hs]
  simp [hzero]

variable (ν : Measure ℕ) [IsProbabilityMeasure ν] {m : ℝ} (hm : 0<m) (hν : offspringMean ν=ENNReal.ofReal m)

include hm hν in
theorem population_limit_of_summable_L1 (hs : Summable (fun n => ∫ T, ‖increment m n T‖ ∂gw ν)) :
    (∀ᵐ T ∂gw ν, Tendsto (fun n => population m n T) atTop (𝓝 (popLimit m T))) ∧
    Integrable (popLimit m) (gw ν) ∧ (∫ T, popLimit m T ∂gw ν)=1 := by
  let f := increment m
  have hi (n : ℕ) : Integrable (f n) (gw ν) := increment_integrable ν hm hν n
  have eqn (n : ℕ) : ∫⁻ T, ‖f n T‖ₑ ∂gw ν = ENNReal.ofReal (∫ T, ‖f n T‖ ∂gw ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi n).norm (ae_of_all _ (fun T => norm_nonneg _))]
    simp only [ofReal_norm]
  have hsum : ∑' n, (∫⁻ T, ‖f n T‖ₑ ∂gw ν) ≠ ∞ := by simp_rw [eqn]; exact hs.tsum_ofReal_ne_top
  have hp : ∑' n, eLpNorm (f n) 1 (gw ν) ≠ ∞ := by
    simpa only [eLpNorm_one_eq_lintegral_enorm (hi _).aestronglyMeasurable] using hsum
  have hc : ∀ᵐ T ∂gw ν, Tendsto (fun n => population m n T) atTop (𝓝 (popLimit m T)) := by
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (p:=(1:ℝ≥0∞)) le_rfl hp] with T ht
    exact limit_of_summable ht.of_norm
  have hint : Integrable (fun T => ∑' n, f n T) (gw ν) := by
    refine ⟨(Measurable.tsum (fun n => measurable_increment m n)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    apply lt_of_le_of_lt (lintegral_mono (fun T => enorm_tsum_le_tsum_enorm (f:=fun n => f n T)))
    rw [lintegral_tsum (fun n => (hi n).aestronglyMeasurable.enorm)]; exact hsum.lt_top
  exact ⟨hc,(integrable_const 1).add hint,popLimit_mean_of_increments ν m hi hs (increment_mean_zero ν hm hν) hint⟩

include hm hν in
theorem normalized_limit_positive (hs : Summable (fun n => ∫ T, ‖increment m n T‖ ∂gw ν))
    (hL : ∀ᵐ k ∂ν, 1 ≤ k) (hbr : ν (Set.Ici 2) ≠ 0) :
    ∀ᵐ T ∂gw ν, ∀ v : Address, 0<popLimit m (below T v) := by
  obtain ⟨hc,_,hmean⟩ := population_limit_of_summable_L1 ν hm hν hs
  have hn : ∀ᵐ T ∂gw ν, 0≤popLimit m T := hc.mono fun T ht => le_of_tendsto_of_tendsto'
    (tendsto_const_nhds (x:=(0:ℝ))) ht (fun n => population_nn hm n T)
  have hpos := ae_strict_pos_of_smoothing ν hm hL hbr (measurable_popLimit m) hmean hn (popLimit_smoothing ν m hc)
  exact ae_all_iff.mpr (fun v => (below_preserving ν v).quasiMeasurePreserving.tendsto_ae hpos)

#print axioms population_limit_of_summable_L1
#print axioms normalized_limit_positive
end
end KiwiLean.S0012
