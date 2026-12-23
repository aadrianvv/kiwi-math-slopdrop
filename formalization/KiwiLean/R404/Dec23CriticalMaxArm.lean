import KiwiLean.R404.Dec23EuclideanMaxRadius
import KiwiLean.R398.ArmDomain

/-! No percolation scaling-limit or comparison assumption is hidden in this
transfer. The single asymptotic premise is the Euclidean one-arm theorem
`R398.sharpOneArm`, whose direct native adapter lives in the optional tree.
The lower bound holds for every lattice scale, not just asymptotically. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

theorem critical_box_arms_from_disk_limit {c : ℝ} (hc : 0<c)
    (lim : Tendsto (fun r : ℝ => r^armExponent * diskProb r) atTop (𝓝 c)) :
    ∃ K k : ℝ, 0<K ∧ 0<k ∧ ∀ L : ℕ, 0<L →
      (k*(L:ℝ)^(-armExponent) ≤ (siteLaw critical).real {ω | (L:ℝ≥0∞)≤clusterRadius ω}) ∧
      (siteLaw critical).real {ω | (L:ℝ≥0∞)≤clusterRadius ω} ≤ K*(L:ℝ)^(-armExponent) := by
  have ha : 0 < armExponent := by norm_num [armExponent]
  have low := lim.eventually (eventually_gt_nhds (show c/2 < c by linarith))
  have hi := lim.eventually (eventually_lt_nhds (show c<c+1 by linarith))
  obtain ⟨R,H⟩ := eventually_atTop.mp (low.and hi)
  let d : ℝ := max 2 R
  let A : ℝ := max (c+1) (d^armExponent)
  have d2 : 2≤d := le_max_left _ _
  have dR : R≤d := le_max_right _ _
  have dp : 0<d := by linarith
  have Ap : 0<A := (Real.rpow_pos_of_pos dp _).trans_le (le_max_right _ _)
  have upper (r : ℝ) (rp : 0<r) : diskProb r ≤ A*r^(-armExponent) := by
    rw [Real.rpow_neg rp.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos rp _),mul_comm]
    by_cases large : R≤r
    · exact (H r large).2.le.trans (le_max_left _ _)
    · exact ((mul_le_of_le_one_right (Real.rpow_nonneg rp.le _) (show diskProb r≤1 from measureReal_le_one)).trans
        (Real.rpow_le_rpow rp.le ((lt_of_not_ge large).le.trans dR) ha.le)).trans (le_max_right _ _)
  refine ⟨A*2^armExponent,(c/2)*d^(-armExponent),by positivity,by positivity,?_⟩
  intro L hL
  have Lp : 0<(L:ℝ) := Nat.cast_pos.mpr hL
  have L1 : 1≤(L:ℝ) := by exact_mod_cast hL
  have scale : R≤d*(L:ℝ) := dR.trans (le_mul_of_one_le_right dp.le L1)
  have ge : 2*(L:ℝ) ≤ d*(L:ℝ) := mul_le_mul_of_nonneg_right d2 Lp.le
  obtain ⟨small,big⟩ := box_arm_sandwich critical hL
  constructor
  · have lower_r : (c/2)*(d*(L:ℝ))^(-armExponent) ≤ diskProb (d*L) := by
      rw [Real.rpow_neg (mul_pos dp Lp).le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos (mul_pos dp Lp) _),mul_comm (diskProb _)]
      exact (H _ scale).1.le
    have mono : diskProb (d*(L:ℝ)) ≤ diskProb (2*L) :=
      measureReal_mono (fun _ ⟨x,hx,far⟩ => ⟨x,hx,ge.trans far⟩)
    rw [Real.mul_rpow dp.le Lp.le,←mul_assoc] at lower_r
    exact lower_r.trans (mono.trans small)
  · refine big.trans ((upper _ (half_pos Lp)).trans_eq ?_)
    rw [Real.div_rpow Lp.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
    ring

#print axioms critical_box_arms_from_disk_limit
end KiwiLean.R404.Triangular
