import KiwiLean.R007.ExactTruePairedUpper
import KiwiLean.R007.ExactQuarterSplitLimit
import KiwiLean.R007.OrdinaryCanonicalSlopeGate
/-! Genuine upper bound for the TWO random partition shapes and
TWO exact original areas, at their true stationary persistence rate.
No theorem about a hypothetical joint posterior is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set Temperature SideCLT PartitionSmooth
open scoped ENNReal Topology
theorem joint_polynomial_at_stationary {θ D:ℝ}(tp:0≤θ)(dp:0<D)(stationary:StationaryPrefactor θ D):
    ∃ l : ℕ, ∃ B : ℝ, 0 ≤ B ∧ JointPolynomialBound θ l B := by
  obtain ⟨C,cp,k,L,gate⟩:=Gaussian.true_low_slope_at_stationary dp stationary
  obtain ⟨_,large,_⟩:=quarter_split_asymptotic temperature temperature_pos temperature_large
  apply polynomial_from_quarter (A:=4^θ*C) (mul_nonneg (rpow_nonneg (by norm_num) _) cp.le) k
  filter_upwards [large.eventually_ge_atTop L,temperature_large.eventually_ge_atTop 32] with n ok big
  intro mp lp R rp
  let M:=temperature n;let d:=quarterSide M;let q:=boltzTilt M mp
  have K:(d:ℝ)≤M/4:=Nat.floor_le (div_nonneg mp.le (by norm_num))
  have J:M/4<(d:ℝ)+1:=Nat.lt_floor_add_one _
  have small:(d:ℝ)≤M:=by linarith
  have S:M^θ≤(4:ℝ)^θ*((d:ℝ)+1)^θ:= by
    rw [←Real.mul_rpow (by norm_num:0≤(4:ℝ)) (by positivity:0≤(d:ℝ)+1)]
    exact Real.rpow_le_rpow mp.le (by linarith) tp
  have bm:MeasurableSet (lowAt M R):=measurableSet_le measurable_const (measurable_fst.div_const _)
  have E:(earlyLaw q lp).real (lowAt M R)=(pairLaw q d).real {v| -R≤cutTolerance lp (contrastRow v)/sqrt M}:=
    congrArg ENNReal.toReal (Measure.map_apply (measurable_of_countable (earlyTriple lp)) bm)
  rw [E]
  have F:=gate lp ok mp small rp
  change M^θ*(pairLaw q d).real _≤_
  calc _≤((4:ℝ)^θ*((d:ℝ)+1)^θ)*(pairLaw q d).real _:=mul_le_mul_of_nonneg_right S measureReal_nonneg
       _=(4:ℝ)^θ*(((d:ℝ)+1)^θ*(pairLaw q d).real _) :=mul_assoc _ _ _
       _≤(4:ℝ)^θ*(C*(1+R)^k):=mul_le_mul_of_nonneg_left F (rpow_nonneg (by norm_num) _)
       _=_:=by ring
#print axioms joint_polynomial_at_stationary

theorem genuine_paired_area_upper_at_stationary {θ D:ℝ}(tp:0≤θ)(dp:0<D)(stationary:StationaryPrefactor θ D):
    ∃U:ℝ,0<U ∧ ∀ᶠ n in atTop,twoSideScale θ n*orderedRaw (originalTilt n) n≤U:=by
  obtain ⟨l,B,b,H⟩ := joint_polynomial_at_stationary tp dp stationary
  exact actual_paired_numerator_upper θ l b H
#print axioms genuine_paired_area_upper_at_stationary
end KiwiLean.R007.BlockFourier.MacroBridge
