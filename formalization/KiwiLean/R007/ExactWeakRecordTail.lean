import KiwiLean.R007.ExactWeakBridgeCore
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Localization for arbitrary weakly convergent outside records. The
record may change sample space in every row, and its two terminal
charges need not be bounded, independent or have a density. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal BoundedContinuousFunction

def tailRamp {E:Type*} [TopologicalSpace E] (h:C(E,ℝ))(R:ℝ):E→ᵇℝ:=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x=>min 1 (max 0 (h x-R)))
    (continuous_const.min (continuous_const.max (h.continuous.sub continuous_const))) 1
    (fun x=>by rw[Real.norm_of_nonneg (le_min zero_le_one (le_max_left ..))];exact min_le_left ..)

theorem tailRamp_mem {E:Type*}[TopologicalSpace E](h:C(E,ℝ))(R:ℝ)(x:E):
    0≤tailRamp h R x ∧ tailRamp h R x≤1:=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem tailRamp_full {E:Type*}[TopologicalSpace E](h:C(E,ℝ)){R:ℝ}{x:E}(hx:R+1≤h x):
    tailRamp h R x=1:=by
  change min 1 (max 0 (h x-R))=1
  apply min_eq_left;exact (show 1≤h x-R by linarith).trans (le_max_right ..)

theorem weak_record_tail {E Ω':Type*}{Ω:ℕ→Type*}
    [TopologicalSpace E][MeasurableSpace E][BorelSpace E]
    [∀j,MeasurableSpace (Ω j)][MeasurableSpace Ω']
    (μ:∀j,Measure (Ω j))[∀j,IsProbabilityMeasure (μ j)](ν:Measure Ω')[IsProbabilityMeasure ν]
    (X:∀j,Ω j→E)(Z:Ω'→E)(weak:TendstoInDistribution X atTop Z μ ν)
    (h:C(E,ℝ)){ε:ℝ}(ep:0<ε):∃R:ℕ,
    (∫x,tailRamp h (R:ℝ) (Z x) ∂ν)<ε ∧
    ∀ᶠ j in atTop,(∫x,tailRamp h (R:ℝ) (X j x) ∂μ j)<ε:=by
  have H:Tendsto (fun n:ℕ=>∫x,tailRamp h (n:ℝ) (Z x) ∂ν) atTop (𝓝 (∫_x:Ω',(0:ℝ) ∂ν)):=by
    apply tendsto_integral_of_dominated_convergence (fun _:Ω'=>1)
    · intro n;exact ((tailRamp h n).continuous.aemeasurable.comp_aemeasurable weak.aemeasurable_limit).aestronglyMeasurable
    · exact integrable_const 1
    · intro n;apply ae_of_all;intro x
      rw [Real.norm_of_nonneg (tailRamp_mem ..).1];exact (tailRamp_mem h n (Z x)).2
    · apply ae_of_all;intro x;apply tendsto_const_nhds.congr'
      obtain ⟨N,hN⟩:=exists_nat_ge (h (Z x))
      filter_upwards [eventually_ge_atTop N] with n hn
      have A: h (Z x)≤(n:ℝ):=hN.trans (by exact_mod_cast hn)
      change 0=min 1 (max 0 (h (Z x)-n))
      rw [max_eq_left (sub_nonpos.mpr A),min_eq_right zero_le_one]
  rw [integral_zero] at H
  obtain ⟨R,k⟩:=(H.eventually (gt_mem_nhds ep)).exists
  exact ⟨R,k,(weak_bounded_observable μ ν X Z weak (tailRamp h R)).eventually (gt_mem_nhds k)⟩

#print axioms weak_record_tail
end KiwiLean.R007.BlockFourier.MacroBridge
