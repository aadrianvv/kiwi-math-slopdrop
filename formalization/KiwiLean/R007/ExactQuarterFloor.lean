import KiwiLean.R007.ExactObservedTripleCompact
import KiwiLean.R007.ExactStationaryLowBox
import KiwiLean.R007.ExactScaledRealized

/-! Compact control on realized observations gives a uniform central
floor for the true integer-side prices. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature PartitionSmooth
open scoped ENNReal Topology

theorem central_pair_floor_of_compact {θ D : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stat : StationaryPrefactor θ D)
    (late : ∀ R : ℝ, 0 < R → ∃ p : ℝ, 0 < p ∧ ∀ᶠ n in atTop,
      ∀ X : QuarterInput n, X.obs ∈ arrivalBox R → p ≤ X.price) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ d e,
      |loc (temperature n) d| ≤ 1 → |loc (temperature n) e| ≤ 1 → c ≤ trueScaledPair θ n d e := by
  obtain ⟨R,rp,a,ap,early⟩ := stationary_quarter_low_box tp dp stat
  obtain ⟨p,hp,H⟩ := late (16*R) (by positivity)
  obtain ⟨_,large,_⟩ := quarter_split_asymptotic temperature temperature_pos temperature_large
  refine ⟨p*a^2,by positivity,?_⟩
  filter_upwards [early,H,large.eventually_gt_atTop 0,temperature_large.eventually_ge_atTop 100]
    with n hn bound lp big
  intro d e hd he
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (central_quarter_le big hd)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (central_quarter_le big he)
  apply scaled_realized_lower n _ u v lp _ (low_wing_box_meas ..) hp ap (hn lp)
  intro x y hx hy
  let X : QuarterInput n := ⟨u,v,lp,x,y⟩
  exact bound X (true_quarter_observation_box (by linarith) rp.le X hd he
    hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2)

#print axioms central_pair_floor_of_compact
end KiwiLean.R007.BlockFourier.MacroBridge
