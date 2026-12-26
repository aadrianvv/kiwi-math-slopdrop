import KiwiLean.R404.RingRoughPaintSnapshot

/-! A single sequence of nearby integer meshes eventually clears
every prescribed denominator. The relative change of mesh vanishes,
so the rounding does not move any physical observation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
def rank (n : ℕ) := Nat.findGreatest (fun j => j * j.factorial ≤ n) n
def stride (n : ℕ) := (rank n).factorial
def index (n : ℕ) := n + (stride n - 1 - n % stride n)

theorem rank_high : Tendsto rank atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (k*k.factorial)] with n a b
  exact Nat.le_findGreatest a b

theorem stride_bound (n : ℕ) : rank n * stride n ≤ n :=
  Nat.findGreatest_spec (P:=fun j => j * j.factorial ≤ n) (Nat.zero_le n) (by simp)

theorem index_high : Tendsto index atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ index n by unfold index;omega) tendsto_id

theorem clears {d : ℕ} (dp : 0 < d) : ∀ᶠ n in atTop, d ∣ index n + 1 := by
  filter_upwards [rank_high.eventually (eventually_ge_atTop d)] with n big
  have pos : 0 < stride n := Nat.factorial_pos _
  have id : index n+1 = stride n * (n/stride n + 1) := by
    rw [Nat.mul_add,Nat.mul_one,index]
    have := Nat.mod_add_div n (stride n)
    have := Nat.mod_lt n pos
    omega
  rw [id]
  exact dvd_mul_of_dvd_left (Nat.dvd_factorial dp big) _

theorem ratio : Tendsto (fun n => meshRadius (index n)/meshRadius n) atTop (𝓝 1) := by
  have lim : Tendsto (fun n => ((rank n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp rank_high)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => 1+(rank n:ℝ)⁻¹) atTop (𝓝 (1:ℝ)) by simpa using lim.const_add 1)
  · filter_upwards with n
    rw [le_div_iff₀ (mesh_pos n),one_mul]
    unfold meshRadius index
    exact add_le_add_left (by exact_mod_cast Nat.le_add_right _ _) _
  filter_upwards [rank_high.eventually (eventually_gt_atTop 0)] with n pos
  have p : 0 < (rank n:ℝ) := by exact_mod_cast pos
  have h : (rank n:ℝ)*stride n ≤ (n:ℝ) := by exact_mod_cast stride_bound n
  have b : (index n:ℝ) ≤ (n:ℝ)+stride n := by exact_mod_cast (show index n ≤ n+stride n by unfold index;omega)
  rw [div_le_iff₀ (mesh_pos n),add_mul,one_mul,← sub_le_iff_le_add',le_inv_mul_iff₀ p]
  unfold meshRadius
  nlinarith

#print axioms clears
#print axioms ratio
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
