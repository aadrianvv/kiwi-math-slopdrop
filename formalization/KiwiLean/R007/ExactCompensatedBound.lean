import KiwiLean.R007.ExactWeightedQuarterLaw
import KiwiLean.R007.ExactAllShellDecay
import KiwiLean.R007.ExactUnequalCountDrift
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The exact two-charge shell decay absorbs both inverse damping
factors. This bound holds pointwise on the unconditioned early arrays. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature SharedIncoming
open scoped ENNReal Topology

private theorem damping_pays_shell (D B x y : ℝ) (dp : 0 ≤ D) (db : D ≤ B) :
    exp (-((1/4 : ℝ)/2) * (toleranceShell D x y : ℝ)) ≤
      exp ((B + 2)/16) * (slopeDamping x * slopeDamping y) := by
  let j := toleranceShell D x y
  obtain ⟨lx, ly⟩ := shell_sublevel (D := D) (x := x) (y := y) (le_refl j)
  have low : -(D + 2 * ((j : ℝ) + 1)) ≤ 0 := by
    exact neg_nonpos.mpr (by positivity)
  unfold slopeDamping
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [db, le_min low lx, le_min low ly]

def dampingCap (B : ℝ) : ℝ :=
  (reserveConstant 1 / ((1/32) * sqrt (1/32))) ^ 2 *
    (1 + 8 * exp (Temperature.macroVarianceCap (1/4) * (1/4 : ℝ) ^ 2 / 8)) *
      exp ((B + 2)/16)

theorem dampingCap_pos (B : ℝ) : 0 < dampingCap B := by
  have p := reserveConstant_pos 1
  unfold dampingCap
  positivity

def lateWidth (n d : ℕ) : ℕ :=
  2 * reserveSixteenth (temperature n) + lateRemainder (temperature n) d

theorem compensated_bound (n d e : ℕ) (big : 32 ≤ temperature n)
    (dl : temperature n / 2 ≤ d) (dh : (d : ℝ) ≤ temperature n)
    (el : temperature n / 2 ≤ e) (eh : (e : ℝ) ≤ temperature n)
    {B : ℝ} (off : |(sideCount (originalTilt n) d - sideCount (originalTilt n) e) /
      sqrt (temperature n)| ≤ B) (z : TwoQuarterPairs n) :
    0 ≤ compensatedPrice n (lateWidth n d) (lateWidth n e) z ∧
      compensatedPrice n (lateWidth n d) (lateWidth n e) z ≤ dampingCap B := by
  let M := temperature n
  let L := quarterSide M
  let N := reserveSixteenth M
  let q := originalTilt n
  obtain ⟨lp, np, lc, _, nr, bn, ed, wd⟩ := quarter_split_geometry big d dl dh
  obtain ⟨_, _, _, _, _, _, ee, we⟩ := quarter_split_geometry big e el eh
  let X := unpackQuarter n (lateWidth n d) (lateWidth n e) lp z
  let D := |sideOffset q L (lateWidth n d) (lateWidth n e)| / sqrt M
  have dn : 0 ≤ D := div_nonneg (abs_nonneg _) (sqrt_nonneg _)
  have db : D ≤ B := by
    rw [abs_div, abs_of_nonneg (sqrt_nonneg _)] at off
    dsimp only [D, sideOffset, L, M, lateWidth, q]
    rw [ed, ee]
    exact off
  have h := true_all_shell_decay (M := M) (a := 1/4) (B := 1) (h := 1/32)
    (by dsimp only [M]; linarith only [big]) (by norm_num) (by norm_num) 1 1 L N N
    (lateRemainder M d) (lateRemainder M e) n lp np np (by linarith only [lc])
    (by simpa only [one_mul] using bn) (by simpa only [one_mul] using bn)
    (by linarith only [nr]) (by linarith only [nr])
    (by simpa only [one_mul] using wd) (by simpa only [one_mul] using we) X.x X.y
  let A := (reserveConstant 1 / ((1/32) * sqrt (1/32))) ^ 2 *
    (1 + 8 * exp (Temperature.macroVarianceCap (1/4) * (1/4 : ℝ) ^ 2 / 8))
  have an : 0 ≤ A := by dsimp only [A]; positivity
  let j := genuineShell lp M D (X.x, X.y)
  have bound : X.price ≤ A * exp (-((1/4 : ℝ)/2) * (j : ℝ)) := by
    unfold A
    rw [pow_two]
    simp only [one_mul] at h
    exact h
  have cost : exp (-((1/4 : ℝ)/2) * (j : ℝ)) ≤
      exp ((B + 2)/16) * twoDamping (quarterTriples n z) := by
    simp only [twoDamping, quarterTriples, Prod.map, quarterTriple, dite_eq_left lp]
    exact damping_pays_shell D B _ _ dn db
  rw [compensatedPrice, dite_eq_left lp]
  have dp := twoDamping_pos (quarterTriples n z)
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg) dp.le, (div_le_iff₀ dp).mpr ?_⟩
  exact (bound.trans (mul_le_mul_of_nonneg_left cost an)).trans_eq (mul_assoc _ _ _).symm

theorem typical_quarter_side (d : ℕ → ℕ) {x : ℝ}
    (dx : Tendsto (fun n => loc (temperature n) (d n)) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, temperature n / 2 ≤ d n ∧ (d n : ℝ) ≤ temperature n ∧
      0 < quarterSide (temperature n) ∧ quarterSide (temperature n) + lateWidth n (d n) = d n := by
  have H := macroscopic_side_of_loc temperature temperature_pos temperature_large d dx
  have bl : 1/2 < b := by unfold b; linarith only [log_two_gt_d9]
  have br : b < 1 := by unfold b; linarith only [log_two_lt_d9]
  filter_upwards [H.eventually (lt_mem_nhds bl), H.eventually (gt_mem_nhds br),
    temperature_large.eventually_ge_atTop 32] with n lo hi big
  have dl : temperature n / 2 ≤ d n := by
    linarith only [(lt_div_iff₀ (temperature_pos n)).mp lo]
  have dh : (d n : ℝ) ≤ temperature n := by
    simpa only [one_mul] using ((div_lt_iff₀ (temperature_pos n)).mp hi).le
  obtain ⟨lp, _, _, _, _, _, eq, _⟩ := quarter_split_geometry big (d n) dl dh
  exact ⟨dl, dh, lp, eq⟩

#print axioms compensated_bound
end KiwiLean.R007.BlockFourier.MacroBridge
