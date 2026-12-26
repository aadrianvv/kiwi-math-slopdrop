import KiwiLean.R007.OrdinaryMarkedCaps
import KiwiLean.R007.OrdinaryRetainedApproximation

/-! At a fixed wall height the marked probability has a limiting ratio.
First remove the motion of the two ends, then let the omitted middle
cost tend to zero. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.P4a
open KiwiLean.R007.BlockApprox KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.MacroBridge
open scoped ENNReal Topology

theorem marked_compact_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {K : ℕ} (kp : 0 < K) {a D η θ : ℝ} (ap : 0 < a) (au : a < 1)
    (dp : 0 ≤ D) (hp : 0 < η) (tp : 0 < θ)
    {m : ℕ → ℕ} {M : ℕ → ℝ} (ml : Tendsto m atTop atTop) (mp : ∀ n, 0 < M n)
    (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ)) (r s d : ℝ) :
    ∃ c : ℝ, Tendsto (fun n => markedPrice J D η (mp n)
      (ordinaryCompactComparison K a (m n) (slopeThreshold (M n) r) ∩ areaMarks (mp n) (m n) s d))
      atTop (𝓝 c) := by
  apply marked_approximation_limit
  intro ε ep
  obtain ⟨j,p,L,v,A,B,su,sv,ma,mb,S⟩ := marked_caps law kp ap au ep tp r s d
  let T := fun n => log ((m n : ℝ)+1)
  let f := ordinaryFixedPrice J L D η v A B
  obtain ⟨c,hc⟩ : ∃ c : ℝ, Tendsto (fun n => f (T n)) atTop (𝓝 c) :=
    actual_randomized_endpoint_limits (ordinaryCapLaw P j) law dp hp (entranceLoad j) v
      su sv ma mb T (ordinary_side_log_tendsto ml)
  refine ⟨_,_,hc.mul_const (sumTailPrice θ s),?_⟩
  filter_upwards [S ml mp cap heat,ml.eventually_gt_atTop 0,cap,
    (ordinary_side_log_tendsto ml).eventually_ge_atTop 1] with n approx hm lim time
  have H := approx hm lim (grid (T n)) (fun q => softProfile (T n) D η (grid (T n) q))
    time (grid_mem (zero_le_one.trans time)) (fun _ => mul_nonneg dp (exp_pos _).le)
  dsimp only [f]
  rw [markedPrice,dite_eq_left ⟨hm,lim⟩,ordinary_fixed_price_eq J L D η v ma mb,div_mul_eq_mul_div]
  exact marked_price_div (show 0 ≤ softMass P J (T n) D η from measureReal_nonneg) ep H

theorem marked_retained_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {ρ D θ : ℝ} (ar : 1 / sqrt 2 < ρ) (r1 : ρ < 1) (br : packetGain < ρ)
    (dp : 0 ≤ D) (tp : 0 < θ)
    {m : ℕ → ℕ} {M : ℕ → ℝ} (ml : Tendsto m atTop atTop) (mp : ∀ n, 0 < M n)
    (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ)) (r s d : ℝ) :
    ∃ c : ℝ, Tendsto (fun n => markedPrice J D (-log ρ) (mp n)
      (ordinaryEarlyComparison (m n) (m n) (slopeThreshold (M n) r) ∩ areaMarks (mp n) (m n) s d))
      atTop (𝓝 c) := by
  apply marked_approximation_limit
  intro ε ep
  have rp : 0 < ρ := (by positivity : 0 < (1:ℝ)/sqrt 2).trans ar
  obtain ⟨K,a,kp,ap,au,S⟩ := slope_marked_middle law ar r1 br dp (abs_nonneg r) ep
  obtain ⟨c,hc⟩ := marked_compact_limit law kp ap au dp (neg_pos.mpr (log_neg rp r1)) tp
    ml mp cap heat r s d
  refine ⟨_,c,hc,?_⟩
  filter_upwards [ml.eventually S,ml.eventually_gt_atTop 0,cap] with n approx hm lim
  have bound : ∀ k ≤ m n, slopeThreshold (M n) r k ≤ k + |r| * k * sqrt (M n) := by
    intro k _
    rw [slopeThreshold,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self r)
      (Nat.cast_nonneg k)) (sqrt_nonneg _)).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have H := approx hm (mp n) lim (slopeThreshold (M n) r) bound (areaMarks (mp n) (m n) s d)
  rw [markedPrice,markedPrice,dite_eq_left ⟨hm,lim⟩,dite_eq_left ⟨hm,lim⟩]
  exact marked_price_div (show 0 ≤ softMass P J (log ((m n:ℝ)+1)) D (-log ρ)
    from measureReal_nonneg) ep H

#print axioms marked_compact_limit
#print axioms marked_retained_limit
end KiwiLean.R007.Gaussian
