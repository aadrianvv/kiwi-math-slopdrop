module

public import KiwiLean.R400.FixedPositiveDisk

@[expose] public section

/-!
# FIXED-COUNTS.md §3: exact (7) → (6) handoff

Only the majorant and the three stated estimates (7) are inputs,
along with the indicated marked point whose real log value is at
least 0.69. Positivity of Re(W−L) then gives the actual Harnack
and derivative estimates; the two different cutoff constants are
checked by rational arithmetic.
-/

namespace KiwiLean.R400.FixedLogDerivativeEstimates

open Set Filter Metric
open scoped Topology
open FixedPositiveDisk
noncomputable section

structure MajorantAt23 (W L : ℂ → ℂ) (constantBound : ℝ) : Prop where
  positiveDiscrepancy : PositiveRealDisk (W-L) 23
  holomorphicW : DifferentiableOn ℂ W (ball (0:ℂ) 23)
  holomorphicL : DifferentiableOn ℂ L (ball (0:ℂ) 23)
  atZero : (W 0).re ≤ constantBound
  firstDerivative : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖deriv W z‖ ≤ 121/1000
  secondDerivative : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖deriv (deriv W) z‖/2 ≤ 5/1000

private theorem in_big_disk {z : ℂ} (hz : ‖z‖ ≤ 1) : z ∈ ball (0:ℂ) 23 := by
  rw [mem_ball, dist_zero_right]
  linarith

private theorem discrepancy_deriv {W L : ℂ → ℂ} {C : ℝ} (data : MajorantAt23 W L C)
    {z : ℂ} (inside : z ∈ ball (0:ℂ) 23) :
    deriv (W-L) z = deriv W z - deriv L z :=
  ((((data.holomorphicW z inside).differentiableAt (isOpen_ball.mem_nhds inside)).hasDerivAt).sub
    ((data.holomorphicL z inside).differentiableAt (isOpen_ball.mem_nhds inside)).hasDerivAt).deriv

private theorem discrepancy_second_deriv {W L : ℂ → ℂ} {C : ℝ}
    (data : MajorantAt23 W L C) {z : ℂ} (inside : z ∈ ball (0:ℂ) 23) :
    deriv (deriv (W-L)) z = deriv (deriv W) z - deriv (deriv L) z := by
  have eq : deriv (W-L) =ᶠ[𝓝 z] deriv W - deriv L := by
    filter_upwards [isOpen_ball.mem_nhds inside] with w hw
    exact discrepancy_deriv data hw
  rw [eq.deriv_eq]
  exact (((((data.holomorphicW.deriv isOpen_ball) z inside).differentiableAt
      (isOpen_ball.mem_nhds inside)).hasDerivAt).sub
    (((data.holomorphicL.deriv isOpen_ball) z inside).differentiableAt
      (isOpen_ball.mem_nhds inside)).hasDerivAt).deriv

theorem discrepancy_center_upper {W L : ℂ → ℂ} {C : ℝ} (data : MajorantAt23 W L C)
    {mark : ℂ} (unit : ‖mark‖ ≤ 1) (large : 69/100 ≤ (L mark).re) :
    ((W-L) 0).re ≤ (24/22) * (C+121/1000-69/100) := by
  have nonneg := center_nonnegative data.positiveDiscrepancy
  have b := in_big_disk unit
  have harnack := harnack_lower data.positiveDiscrepancy b
  have k : (22:ℝ)/24 ≤ (23-‖mark‖)/(23+‖mark‖) := by
    calc
      _ ≤ (23-‖mark‖)/24 := (div_le_div_iff_of_pos_right (by norm_num)).2 (by linarith)
      _ ≤ _ := by gcongr <;> linarith [norm_nonneg mark]
  have harnack' := (mul_le_mul_of_nonneg_right k nonneg).trans harnack
  have lip : LipschitzOnWith (121/1000) W (closedBall (0:ℂ) 1) :=
    (convex_closedBall (0:ℂ) 1).lipschitzOnWith_of_nnnorm_deriv_le
      (fun z hz => by
        have i := in_big_disk (by simpa only [mem_closedBall, dist_zero_right] using hz)
        exact (data.holomorphicW z i).differentiableAt (isOpen_ball.mem_nhds i))
      (fun z hz => show ‖deriv W z‖ ≤ (121/1000 : ℝ) from data.firstDerivative z
        (by simpa only [mem_closedBall, dist_zero_right] using hz))
  have point : mark ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall, dist_zero_right] using unit
  have holder : ‖W mark-W 0‖ ≤ 121/1000 := by
    have estimate := lip.dist_le_mul mark point 0 (mem_closedBall_self (by norm_num))
    change dist (W mark) (W 0) ≤ (121/1000 : ℝ) * dist mark 0 at estimate
    rw [dist_zero_right, dist_eq_norm] at estimate
    linarith [mul_le_mul_of_nonneg_left unit (by norm_num : (0:ℝ) ≤ 121/1000)]
  have wBound : (W mark).re ≤ C+121/1000 := by
    have ht := (Complex.re_le_norm (W mark-W 0)).trans holder
    rw [Complex.sub_re] at ht
    linarith [data.atZero]
  change (22/24) * ((W-L) 0).re ≤ (W mark - L mark).re at harnack'
  rw [Complex.sub_re] at harnack'
  linarith

private theorem kernel23_le {z : ℂ} (unit : ‖z‖ ≤ 1) (n : ℕ) :
    (46:ℝ)/(23-‖z‖)^n ≤ 46/22^n := by
  have low : (22:ℝ) ≤ 23-‖z‖ := by linarith
  gcongr

theorem derivative_from_majorant {W L : ℂ → ℂ} {C : ℝ} (data : MajorantAt23 W L C)
    {mark : ℂ} (unit : ‖mark‖ ≤ 1) (large : 69/100 ≤ (L mark).re) :
    ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖deriv L z‖ ≤ 121/1000 + (46/22^2) * ((24/22) * (C+121/1000-69/100)) := by
  have nonneg := center_nonnegative data.positiveDiscrepancy
  have dc := discrepancy_center_upper data unit large
  intro z hz
  have b := in_big_disk hz
  have bound := norm_deriv_le data.positiveDiscrepancy b
  have dBound : ‖deriv (W-L) z‖ ≤ (46/22^2) * ((24/22) * (C+121/1000-69/100)) := by
    calc
      _ ≤ (2*23/(23-‖z‖)^2)*((W-L) 0).re := bound
      _ ≤ (46/22^2)*((W-L) 0).re := by
        rw [show (2:ℝ)*23 = 46 by norm_num]
        exact mul_le_mul_of_nonneg_right (kernel23_le hz 2) nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left dc (by norm_num)
  have identity : deriv L z = deriv W z - deriv (W-L) z := by
    rw [discrepancy_deriv data b]
    ring
  rw [identity]
  exact (norm_sub_le _ _).trans (add_le_add (data.firstDerivative z hz) dBound)

theorem second_derivative_from_majorant {W L : ℂ → ℂ} {C : ℝ} (data : MajorantAt23 W L C)
    {mark : ℂ} (unit : ‖mark‖ ≤ 1) (large : 69/100 ≤ (L mark).re) :
    ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖deriv (deriv L) z‖/2 ≤ 5/1000 + (46/22^3) * ((24/22) * (C+121/1000-69/100)) := by
  have nonneg := center_nonnegative data.positiveDiscrepancy
  have dc := discrepancy_center_upper data unit large
  intro z hz
  have b := in_big_disk hz
  have bound := norm_second_deriv_half_le data.positiveDiscrepancy b
  have dBound : ‖deriv (deriv (W-L)) z‖/2 ≤ (46/22^3) * ((24/22) * (C+121/1000-69/100)) := by
    calc
      _ ≤ (2*23/(23-‖z‖)^3)*((W-L) 0).re := bound
      _ ≤ (46/22^3)*((W-L) 0).re := by
        rw [show (2:ℝ)*23 = 46 by norm_num]
        exact mul_le_mul_of_nonneg_right (kernel23_le hz 3) nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left dc (by norm_num)
  have identity : deriv (deriv L) z = deriv (deriv W) z - deriv (deriv (W-L)) z := by
    rw [discrepancy_second_deriv data b]
    ring
  rw [identity]
  calc
    _ ≤ (‖deriv (deriv W) z‖+‖deriv (deriv (W-L)) z‖)/2 :=
      (div_le_div_iff_of_pos_right (by norm_num)).2 (norm_sub_le _ _)
    _ = ‖deriv (deriv W) z‖/2 + ‖deriv (deriv (W-L)) z‖/2 := by ring
    _ ≤ _ := add_le_add (data.secondDerivative z hz) dBound

theorem critical_bound6 {W L : ℂ → ℂ} (data : MajorantAt23 W L (868/100))
    {mark : ℂ} (unit : ‖mark‖ ≤ 1) (large : 69/100 ≤ (L mark).re)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖deriv L z‖ < 97/100 :=
  (derivative_from_majorant data unit large z hz).trans_lt (by norm_num)

theorem locally_univalent_bound6 {W L : ℂ → ℂ} (data : MajorantAt23 W L (1182/100))
    {mark : ℂ} (unit : ‖mark‖ ≤ 1) (large : 69/100 ≤ (L mark).re)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖deriv L z‖ < 130/100 ∧ ‖deriv (deriv L) z‖/2 < 7/100 :=
  ⟨(derivative_from_majorant data unit large z hz).trans_lt (by norm_num),
    (second_derivative_from_majorant data unit large z hz).trans_lt (by norm_num)⟩

end
end KiwiLean.R400.FixedLogDerivativeEstimates
