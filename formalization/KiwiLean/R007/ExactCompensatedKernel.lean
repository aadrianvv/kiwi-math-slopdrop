import KiwiLean.R007.ExactCompensatedBound
import KiwiLean.R007.ExactUniformLatePrice

/-! Compact convergence of the compensated two-pin prices. The cutoff on
the limiting integrand only affects unrealized records. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature SharedIncoming
open scoped ENNReal Topology BoundedContinuousFunction

theorem twoDamping_continuous : Continuous twoDamping := by
  unfold twoDamping slopeDamping
  fun_prop

def compensatedKernel {K : Arrival → ℝ} (kc : Continuous K) (kp : ∀ q, 0 < K q) (x y B : ℝ) :
    (LowTriple × LowTriple) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => min (dampingCap B) (K (x, y, z) / twoDamping z))
    (continuous_const.min ((kc.comp (by fun_prop : Continuous
      (fun z : LowTriple × LowTriple => (x, y, z)))).div twoDamping_continuous
        (fun z => (twoDamping_pos z).ne'))) (dampingCap B)
    (by
      intro z
      rw [Real.norm_of_nonneg (le_min (dampingCap_pos B).le
        (div_pos (kp _) (twoDamping_pos _)).le)]
      exact min_le_left _ _)

theorem compensatedKernel_pos {K : Arrival → ℝ} (kc : Continuous K) (kp : ∀ q, 0 < K q)
    (x y B : ℝ) (z : LowTriple × LowTriple) : 0 < compensatedKernel kc kp x y B z :=
  lt_min (dampingCap_pos _) (div_pos (kp _) (twoDamping_pos _))

theorem compensatedKernel_le {K : Arrival → ℝ} (kc : Continuous K) (kp : ∀ q, 0 < K q)
    (x y B : ℝ) (z : LowTriple × LowTriple) : compensatedKernel kc kp x y B z ≤ dampingCap B :=
  min_le_left _ _

def tiltedLate (d e : ℕ → ℕ) (n : ℕ) : TwoQuarterPairs n → ℝ :=
  compensatedPrice n (lateWidth n (d n)) (lateWidth n (e n))

theorem compensated_typical {x y : ℝ} {d e : ℕ → ℕ}
    (dx : Tendsto (fun n => loc (temperature n) (d n)) atTop (𝓝 x))
    (ey : Tendsto (fun n => loc (temperature n) (e n)) atTop (𝓝 y)) :
    ∀ᶠ n in atTop, ∀ z, 0 ≤ tiltedLate d e n z ∧
      tiltedLate d e n z ≤ dampingCap (|2 * (x - y)| + 1) := by
  have H := unequal_side_count_drift temperature temperature_pos temperature_large d e dx ey
  filter_upwards [typical_quarter_side d dx, typical_quarter_side e ey,
    temperature_large.eventually_ge_atTop 32,
    H.abs.eventually (gt_mem_nhds (lt_add_one _))] with n a b big off
  exact compensated_bound n (d n) (e n) big a.1 a.2.1 b.1 b.2.1 off.le

theorem compensated_on_realized {K : Arrival → ℝ} (kc : Continuous K) (kp : ∀ q, 0 < K q)
    (ku : UniformLatePrice K) {x y : ℝ} {d e : ℕ → ℕ}
    (dx : Tendsto (fun n => loc (temperature n) (d n)) atTop (𝓝 x))
    (ey : Tendsto (fun n => loc (temperature n) (e n)) atTop (𝓝 y))
    (C : Set (LowTriple × LowTriple)) (hc : IsCompact C) (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, quarterTriples n z ∈ C →
      |tiltedLate d e n z -
        compensatedKernel kc kp x y (|2 * (x - y)| + 1) (quarterTriples n z)| < ε := by
  apply uniform_on_realized_records quarterTriples (tiltedLate d e) _ C hc
    (compensatedKernel kc kp x y (|2 * (x - y)| + 1)).continuous.continuousOn _ ep
  intro j hj z q _ hz
  let R := fun k => (loc (temperature (j k)) (d (j k)), loc (temperature (j k)) (e (j k)),
    quarterTriples (j k) (z k))
  have J := hj.tendsto_atTop
  have H : Tendsto R atTop (𝓝 (x,y,q)) :=
    (dx.comp J).prodMk_nhds ((ey.comp J).prodMk_nhds hz)
  let A := fun k => if lp : 0 < quarterSide (temperature (j k)) then
    (unpackQuarter (j k) (lateWidth (j k) (d (j k))) (lateWidth (j k) (e (j k))) lp (z k)).price
    else 0
  have AL : Tendsto A atTop (𝓝 (K (x, y, q))) := by
    apply ((kc.tendsto _).comp H).congr_dist
    apply Metric.tendsto_nhds.mpr
    intro δ dp
    filter_upwards [J.eventually (ku _ H.isCompact_insert_range δ dp),
      J.eventually (typical_quarter_side d dx), J.eventually (typical_quarter_side e ey)]
      with k hit wd we
    let X := unpackQuarter (j k) (lateWidth (j k) (d (j k))) (lateWidth (j k) (e (j k)))
      wd.2.2.1 (z k)
    have E : X.obs = R k := by
      unfold X R
      rw [unpackQuarter_obs, wd.2.2.2, we.2.2.2]
    have close := hit X (by rw [E]; exact mem_insert_of_mem _ (mem_range_self k))
    rw [E] at close
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
    simpa only [Function.comp_apply, A, dite_eq_left wd.2.2.1, X] using close
  have L := AL.div ((twoDamping_continuous.tendsto q).comp hz) (twoDamping_pos q).ne'
  let B := |2 * (x - y)| + 1
  change Tendsto _ _ (𝓝 (min (dampingCap B) (K (x, y, q) / twoDamping q)))
  apply (tendsto_const_nhds.min L).congr'
  filter_upwards [J.eventually (compensated_typical dx ey),
      J.eventually (typical_quarter_side d dx)] with k b wd
  have cap := (b (z k)).2
  rw [← min_eq_right cap]
  simp only [A, tiltedLate, compensatedPrice, B, dite_eq_left wd.2.2.1, Pi.div_apply, Function.comp_apply]

#print axioms compensated_on_realized
end KiwiLean.R007.BlockFourier.MacroBridge
