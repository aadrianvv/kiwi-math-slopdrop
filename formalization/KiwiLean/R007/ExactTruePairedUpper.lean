import KiwiLean.R007.ExactQuarterShellBound
import KiwiLean.R007.ExactTwoAreaOrderUpper
import KiwiLean.R007.ExactJointOutsideAbsorption
/-! Global original double-area upper from one ordinary low-slope
envelope: two early powers and both exact-size costs are retained.
The central drift is a CLT-scale side difference, and the original
Durfee tails absorb all remaining powers off the proportional band. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set Temperature SideCLT PartitionSmooth
open scoped ENNReal Topology
theorem polynomial_from_quarter {θ A:ℝ}(an:0≤A)(k:ℕ)
    (low:∀ᶠ n in atTop,∀(mp:0<temperature n)(lp:0<quarterSide (temperature n)),
      scaledLowUpper (boltzTilt (temperature n) mp) lp (temperature n) ((temperature n)^θ) A k):
    ∃ l : ℕ, ∃ B : ℝ, 0 ≤ B ∧ JointPolynomialBound θ l B := by
  obtain ⟨r,rp,offset⟩:=central_offset_envelope
  let δ:=min r (1/8:ℝ)
  let c:=centralPairFee A k
  have cn:0≤c:=by dsimp only[c,centralPairFee];positivity
  have Ap:0≤c*3^(k*2):=mul_nonneg cn (by positivity)
  have dp:0<δ:=lt_min rp (by norm_num)
  apply fill_global_paired_bound θ (k*2) Ap dp
  filter_upwards [low,temperature_large.eventually_ge_atTop 32] with n info big
  intro d e hd he
  let M:=temperature n;have mp:0<M:=temperature_pos n
  have near(i:ℕ)(v:|(i:ℝ)-M*SideCLT.b|<δ*M):|(i:ℝ)/M-SideCLT.b|<r:=by
    have Q:(i:ℝ)/M-b=((i:ℝ)-M*b)/M:=by field_simp [mp.ne']
    rw[Q,abs_div,abs_of_pos mp,div_lt_iff₀ mp]
    exact v.trans_le (mul_le_mul_of_nonneg_right (min_le_left r _) mp.le)
  obtain ⟨dl,dh⟩:=central_side_half_to_one mp d (min_le_right r (1/8:ℝ)) hd
  obtain ⟨el,eh⟩:=central_side_half_to_one mp e (min_le_right r (1/8:ℝ)) he
  have H:=quarter_split_true_side_upper big (rpow_pos_of_pos mp θ) an k n d e dl dh el eh info
  let q:=boltzTilt M mp;let o:=|(sideCount q d-sideCount q e)/sqrt M|
  have Z:=two_location_polynomial (o:=o) (offset M mp d e (near d hd) (near e he)) (abs_nonneg _) (k*2)
  have S:(M^θ)^2=M^(2*θ):=by rw [pow_two,←rpow_add mp];congr 1;ring
  change _≤c*3^(k*2)*(1+|loc M d|)^(k*2)*(1+|loc M e|)^(k*2)
  change (M^θ)^2*(M*sqrt M)^2*(sidePairPrice q d e n).toReal≤c*(1+o)^(k*2) at H
  rw [S] at H
  exact H.trans ((mul_le_mul_of_nonneg_left Z cn).trans_eq (by ring))
#print axioms polynomial_from_quarter

theorem numerator_upper_from_quarter {θ A:ℝ}(an:0≤A)(k:ℕ)
    (low:∀ᶠ n in atTop,∀(mp:0<temperature n)(lp:0<quarterSide (temperature n)),
      scaledLowUpper (boltzTilt (temperature n) mp) lp (temperature n) ((temperature n)^θ) A k):
    ∃U:ℝ,0<U ∧ ∀ᶠ n in atTop,twoSideScale θ n*orderedRaw (originalTilt n) n≤U:=by
  obtain ⟨l,B,b,H⟩ := polynomial_from_quarter an k low
  exact actual_paired_numerator_upper θ l b H
#print axioms numerator_upper_from_quarter
end KiwiLean.R007.BlockFourier.MacroBridge
