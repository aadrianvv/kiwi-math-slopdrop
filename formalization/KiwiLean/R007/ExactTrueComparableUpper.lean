import KiwiLean.R007.ExactCanonicalPairedUpper
import KiwiLean.R007.ExactComparableOrderTransfer
/-! An actual one-sided sharp upper power at the canonical persistence
rate, on original uniform independent partitions of each integer size.
This does not use a conjectural positive lower bound or full prefactor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT BlockFourier BlockFourier.Temperature BlockFourier.MacroBridge
open scoped ENNReal Topology
theorem true_comparable_upper_at_stationary {θ D:ℝ}(tp:0≤θ)(dp:0<D)(stat:StationaryPrefactor θ D):
    ∃C:ℝ,0<C ∧ ∀ᶠ (n:ℕ) in atTop,(n:ℝ)^θ*(comparableProbability n).toReal≤C:=by
  obtain ⟨U,up,upper⟩:=genuine_paired_area_upper_at_stationary tp dp stat
  let c:=(continuumArea b)^θ
  have cp:0<c:=Real.rpow_pos_of_pos continuum_area_at_center_pos _
  let den:=fun n=>(originalScale n*(boltzLaw (originalTilt n)).real (atArea n))^2
  have C:Tendsto den atTop (𝓝 (normalizerPrice^2)):=original_exact_size_price.pow 2
  have np:0<normalizerPrice^2:=sq_pos_of_pos SideCLT.normalizer_pos
  have W:Tendsto (fun n=>c/den n) atTop (𝓝 (c/normalizerPrice^2)):=tendsto_const_nhds.div C np.ne'
  let a:=c/normalizerPrice^2+1
  have ap:0<a:=add_pos (div_pos cp np) zero_lt_one
  refine ⟨2*(U*a),by positivity,?_⟩
  filter_upwards [upper,W.eventually (gt_mem_nhds (lt_add_one _)),eventually_gt_atTop 0] with n H small hn
  have T:=true_temperature_power n hn (2*θ)
  rw [show (2*θ)/2=θ by ring] at T
  have ps:0<originalScale n:=scale_pos_of_integer n
  have S:0<(boltzLaw (originalTilt n)).real (atArea n):=by
    rw [actual_area_count];exact div_pos (mul_pos (total_pos n) (pow_pos (originalTilt n).property.1 _)) (KiwiLean.R007.normalizer_pos _)
  have E:(n:ℝ)^θ*(orderedProbability n).toReal=(twoSideScale θ n*orderedRaw (originalTilt n) n)*(c/den n):=by
    rw [T,ordered_raw_identity]
    dsimp only [twoSideScale,c,den];field_simp [ps.ne',S.ne']
  have aux:0≤c/den n:=div_nonneg cp.le (sq_nonneg _)
  have R:=(mul_le_mul H small.le aux up.le)
  rw [←E] at R
  rw [true_compare_linear]
  have nn:0≤(n:ℝ)^θ/total n:=div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (total_pos n).le
  have E2:(n:ℝ)^θ*(2*(orderedProbability n).toReal-1/total n)=2*((n:ℝ)^θ*(orderedProbability n).toReal)-(n:ℝ)^θ/total n:=by ring
  rw [E2];linarith only[R,nn]
#print axioms true_comparable_upper_at_stationary
end KiwiLean.R007.PartitionSmooth

