import KiwiLean.R033.GridRateLower
import KiwiLean.R033.GridMeshLog

/-! A shrinking mesh identifies the continuous persistence rate once the discretization price is available. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem sech_rate_upper_mesh (G : PathLaw stationary) {β C : ℝ} (rate : HasRate G.samples G.μ β)
    (small : β < 1) (cp : 0 < C) (bound : GridContinuumEstimate G C) : β ≤ 3/16 := by
  let h := fun k : ℕ => 1/(2*(k:ℝ)^2)
  have esc : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have mesh : Tendsto h atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop ?_,?_⟩
    · exact (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) |>.comp esc).const_mul_atTop
        (by norm_num : (0:ℝ) < 2)
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact show 0 < h k by unfold h; positivity
  let R := (log 16 + 2*log (exp (3*C)+C) + 3*log 4)/2
  have rhs := (jumpRate_limit.comp mesh).add (grid_log_small (C:=R) (D:=9/2))
  rw [add_zero] at rhs
  have lhs := rate.2.comp esc
  refine le_of_tendsto_of_tendsto lhs rhs ?_
  filter_upwards [lhs.eventually (gt_mem_nhds small),eventually_ge_atTop 1,
    mesh.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))]
    with k kl kp kh
  have p : 0 < (k:ℝ) := by positivity
  have one : (1:ℝ) ≤ k := by exact_mod_cast kp
  have he : exp (-(k:ℝ)) ≤ survival G.samples G.μ k := by
    change -log (survival G.samples G.μ k) / k < 1 at kl
    have low := (div_lt_iff₀ p).mp kl
    rw [← log_le_log_iff (exp_pos _) (sech_survival_pos G p.le),log_exp]
    linarith
  let n := 2*k^3
  have np : 0 < n := by unfold n; positivity
  have ne : Even n := ⟨_,two_mul _⟩
  have hp : 0 < h k := by unfold h; positivity
  have len : (n:ℝ)*h k = k := by
    unfold h n
    push_cast
    field_simp
  have size : 2*(k:ℝ)^2*h k = 1 := by unfold h; field_simp
  have cost := grid_mesh_log G cp bound np ne hp (le_of_lt kh) one len size he
  have x : (n:ℝ)+2 ≤ 4*(k:ℝ)^3 := by
    unfold n
    push_cast
    linarith [one_le_pow₀ one (n:=3)]
  have l := log_le_log (by positivity) x
  rw [log_mul (by norm_num) (by positivity),log_pow] at l
  push_cast at l
  change -log (survival G.samples G.μ k) / k ≤ jumpRate (h k) + (R+9/2*log k)/k
  rw [div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
  unfold R
  linarith

#print axioms sech_rate_upper_mesh
end KiwiLean.R033
