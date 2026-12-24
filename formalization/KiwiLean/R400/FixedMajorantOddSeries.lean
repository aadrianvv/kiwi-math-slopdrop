module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Odd inverse-square series for the fixed-count Goldberg majorant

The series in FIXED-COUNTS.md §3 converges continuously on the
closed unit disk; its derivative and second derivative are derived
term by term on every smaller disk. The exact derivative bounds
exploit the odd gaps, starting the second derivative at degree one.
-/

namespace KiwiLean.R400.FixedMajorantOddSeries

open Set Filter Metric Complex
open scoped Topology
noncomputable section

def oddIndex (n : ℕ) : ℕ := 2*n+1

def waveTerm (n : ℕ) (z : ℂ) : ℂ := z^(oddIndex n) / ((oddIndex n:ℕ):ℂ)^2

def firstTerm (n : ℕ) (z : ℂ) : ℂ := z^(2*n) / ((oddIndex n:ℕ):ℂ)

def secondTerm (n : ℕ) (z : ℂ) : ℂ :=
  (((2*n+2:ℕ):ℂ) / ((2*n+3:ℕ):ℂ)) * z^(2*n+1)

def oddSeries (z : ℂ) : ℂ := ∑' n, waveTerm n z
def oddFirst (z : ℂ) : ℂ := ∑' n, firstTerm n z
def oddSecond (z : ℂ) : ℂ := ∑' n, secondTerm n z

private theorem index_pos (n : ℕ) : 0 < oddIndex n := by unfold oddIndex; omega

private theorem index_inj : Function.Injective oddIndex := by
  intro a b h
  unfold oddIndex at h
  omega

theorem waveTerm_norm_le (n : ℕ) {z : ℂ} (inside : ‖z‖ ≤ 1) :
    ‖waveTerm n z‖ ≤ 1 / ((oddIndex n:ℕ):ℝ)^2 := by
  rw [waveTerm, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
  apply (div_le_div_iff_of_pos_right (by exact pow_pos (by exact_mod_cast index_pos n) 2)).2
  exact pow_le_one₀ (norm_nonneg _) inside

theorem summable_waveTerm {z : ℂ} (inside : ‖z‖ ≤ 1) :
    Summable (fun n => waveTerm n z) :=
  Summable.of_norm_bounded
    ((Real.summable_one_div_nat_pow (p:=2)).2 (by norm_num) |>.comp_injective index_inj)
    (fun n => waveTerm_norm_le n inside)

theorem oddSeries_continuous_closedDisk : ContinuousOn oddSeries (closedBall (0:ℂ) 1) := by
  apply continuousOn_tsum (fun n => (show Continuous (waveTerm n) by unfold waveTerm; fun_prop).continuousOn)
    ((Real.summable_one_div_nat_pow (p:=2)).2 (by norm_num) |>.comp_injective index_inj)
  intro n z hz
  exact waveTerm_norm_le n (by simpa only [mem_closedBall, dist_zero_right] using hz)

theorem oddSeries_zero : oddSeries 0 = 0 := by
  unfold oddSeries
  have eq (n : ℕ) : waveTerm n 0 = 0 := by simp [waveTerm, (index_pos n).ne']
  simp only [eq, tsum_zero]

private theorem waveTerm_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (waveTerm n) (firstTerm n z) z := by
  have d := ((hasDerivAt_id z).pow (oddIndex n)).div_const
    (((oddIndex n:ℕ):ℂ)^2)
  apply d.congr_deriv
  have nz : ((oddIndex n:ℕ):ℂ) ≠ 0 := by exact_mod_cast (index_pos n).ne'
  have index : oddIndex n - 1 = 2*n := by unfold oddIndex; omega
  simp only [id_eq, mul_one, firstTerm, index]
  field_simp [nz]

private theorem firstShift_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (firstTerm (n+1)) (secondTerm n z) z := by
  have d := ((hasDerivAt_id z).pow (2*(n+1))).div_const ((oddIndex (n+1):ℕ):ℂ)
  apply d.congr_deriv
  have a : 2*(n+1)-1 = 2*n+1 := by omega
  have b : oddIndex (n+1) = 2*n+3 := by unfold oddIndex; omega
  have c : 2*(n+1) = 2*n+2 := by omega
  rw [a,b,c]
  simp only [id_eq, mul_one, secondTerm]
  ring

private theorem firstTerm_norm_le (n : ℕ) {z : ℂ} {rho : ℝ} (below : ‖z‖ ≤ rho) :
    ‖firstTerm n z‖ ≤ (rho^2)^n := by
  have hd : (1:ℝ) ≤ (oddIndex n:ℕ) := by exact_mod_cast index_pos n
  rw [firstTerm, norm_div, norm_pow, Complex.norm_natCast, ← pow_mul]
  calc
    _ ≤ ‖z‖^(2*n) := div_le_self (by positivity) hd
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) below _

private theorem secondTerm_norm_le (n : ℕ) {z : ℂ} {rho : ℝ} (below : ‖z‖ ≤ rho) :
    ‖secondTerm n z‖ ≤ rho*(rho^2)^n := by
  rw [secondTerm,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast,norm_pow]
  have ratio : ((2*n+2:ℕ):ℝ)/((2*n+3:ℕ):ℝ) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    exact_mod_cast (show 2*n+2 ≤ 2*n+3 by omega)
  calc
    _ ≤ 1 * ‖z‖^(2*n+1) := mul_le_mul_of_nonneg_right ratio (by positivity)
    _ ≤ 1 * rho^(2*n+1) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) below _) zero_le_one
    _ = _ := by rw [one_mul, pow_succ, pow_mul, mul_comm]

private theorem geometric_pair {rho : ℝ} (rho0 : 0 ≤ rho) (rlt : rho < 1) :
    HasSum (fun n : ℕ => (rho^2)^n) (1-rho^2)⁻¹ := by
  apply hasSum_geometric_of_norm_lt_one
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_pos (sub_pos.mpr rlt) (show 0 < 1+rho by linarith)]

theorem oddSeries_hasDerivAt {z : ℂ} (inside : ‖z‖ < 1) :
    HasDerivAt oddSeries (oddFirst z) z := by
  obtain ⟨rho, zr, rlt⟩ := exists_between inside
  have rp : 0 < rho := (norm_nonneg z).trans_lt zr
  have uSum := (geometric_pair rp.le rlt).summable
  apply hasDerivAt_tsum_of_isPreconnected (t := ball (0:ℂ) rho) (y₀ := 0)
    uSum isOpen_ball (convex_ball (0:ℂ) rho).isPreconnected
    (fun n w _ => waveTerm_deriv n w)
  · intro n w hw
    have wlt : ‖w‖ < rho := by simpa only [mem_ball, dist_zero_right] using hw
    exact firstTerm_norm_le n wlt.le
  · exact mem_ball_self rp
  · exact summable_waveTerm (by simp)
  · simpa only [mem_ball, dist_zero_right]

private theorem first_summable {z : ℂ} (inside : ‖z‖ < 1) :
    Summable (fun n => firstTerm n z) :=
  Summable.of_norm_bounded ((geometric_pair (norm_nonneg z) inside).summable)
    (fun n => firstTerm_norm_le n (le_refl _))

theorem oddFirst_hasDerivAt {z : ℂ} (inside : ‖z‖ < 1) :
    HasDerivAt oddFirst (oddSecond z) z := by
  obtain ⟨rho, zr, rlt⟩ := exists_between inside
  have rp : 0 < rho := (norm_nonneg z).trans_lt zr
  have uSum := ((geometric_pair rp.le rlt).mul_left rho).summable
  have d : HasDerivAt (fun w => ∑' n, firstTerm (n+1) w) (oddSecond z) z := by
    apply hasDerivAt_tsum_of_isPreconnected (t := ball (0:ℂ) rho) (y₀ := 0)
      uSum isOpen_ball (convex_ball (0:ℂ) rho).isPreconnected
      (fun n w _ => firstShift_deriv n w)
    · intro n w hw
      have wlt : ‖w‖ < rho := by simpa only [mem_ball, dist_zero_right] using hw
      exact secondTerm_norm_le n wlt.le
    · exact mem_ball_self rp
    · exact ((first_summable (z:=0) (by simp)).comp_injective (fun a b h => by omega))
    · simpa only [mem_ball, dist_zero_right]
  apply (d.const_add 1).congr_of_eventuallyEq
  have disk : IsOpen {w : ℂ | ‖w‖ < 1} := isOpen_lt continuous_norm continuous_const
  filter_upwards [disk.mem_nhds inside] with w hw
  change ‖w‖ < 1 at hw
  rw [oddFirst, (first_summable hw).tsum_eq_zero_add]
  simp [firstTerm, oddIndex]

theorem oddFirst_norm_le {z : ℂ} {rho : ℝ} (inside : ‖z‖ ≤ rho) (rlt : rho < 1) :
    ‖oddFirst z‖ ≤ (1-rho^2)⁻¹ := by
  have r0 := (norm_nonneg z).trans inside
  have g := geometric_pair r0 rlt
  have terms : Summable (fun n => ‖firstTerm n z‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => firstTerm_norm_le n inside) g.summable
  unfold oddFirst
  exact (norm_tsum_le_tsum_norm terms).trans ((Summable.tsum_le_tsum
    (fun n => firstTerm_norm_le n inside) terms g.summable).trans_eq g.tsum_eq)

theorem oddSecond_norm_le {z : ℂ} {rho : ℝ} (inside : ‖z‖ ≤ rho) (rlt : rho < 1) :
    ‖oddSecond z‖ ≤ rho*(1-rho^2)⁻¹ := by
  have r0 := (norm_nonneg z).trans inside
  have g := (geometric_pair r0 rlt).mul_left rho
  have terms : Summable (fun n => ‖secondTerm n z‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => secondTerm_norm_le n inside) g.summable
  unfold oddSecond
  exact (norm_tsum_le_tsum_norm terms).trans ((Summable.tsum_le_tsum
    (fun n => secondTerm_norm_le n inside) terms g.summable).trans_eq g.tsum_eq)

end
end KiwiLean.R400.FixedMajorantOddSeries
