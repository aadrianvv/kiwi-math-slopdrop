import KiwiLean.R404.RingRoughRouteLower

/-! Any fixed resolution multiplier is admissible in the sparse
four-arm estimate. Thus we can shrink the radial slack independently
of the angular error. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Real ArmMenger Corridor
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology Classical

theorem sparse_width (charts : DomainCharts) (C : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (siteLaw critical).real (badRow (C*m) r (m*r)) ≤ ε := by
  obtain ⟨d,dp,order⟩ := PivotalAngle.disk_order charts
  obtain ⟨K,kp,pay⟩ := Shore.balanced_four dp order
  filter_upwards [eventually_ge_atTop (4:ℕ),
    (row_cost_vanish (C*K/32)).eventually_lt_const ep] with m big small
  intro r rp
  have step : 2*r+2 ≤ m*r := by have := Nat.mul_le_mul_right r big; omega
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have pos : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  let A := row (C*m) r ∪ row (2*(C*m)) r
  have count : (A.card:ℝ) ≤ 24*((C:ℝ)*m) := by
    have card := (Finset.card_union_le ..).trans (Nat.add_le_add (row_size (C*m) r) (row_size (2*(C*m)) r))
    exact_mod_cast (show A.card ≤ 24*(C*m) by unfold A; omega)
  have val : 0 ≤ K*(4/(m:ℝ))^(5/4:ℝ) := mul_nonneg (zero_le_one.trans kp) (by positivity)
  have bound : 24*((C:ℝ)*m)*(K*(4/(m:ℝ))^(5/4:ℝ)) ≤ ε := by
    apply le_trans _ small.le
    exact le_of_eq (by ring)
  refine (finite_gate_mass critical A (2*r+2) (m*r) ?_).trans
    ((mul_le_mul_of_nonneg_right count val).trans bound)
  intro x _
  refine (pay x _ _ (by omega) step).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) (zero_le_one.trans kp))
  push_cast
  field_simp
  have rr : 1 ≤ (r:ℝ) := by exact_mod_cast rp
  linarith

#print axioms sparse_width
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
