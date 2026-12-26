import KiwiLean.R033.GridLogBounds

/-! Each fixed grid bounds the continuous persistence rate from below. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem grid_log_small {C D : ℝ} :
    Tendsto (fun n : ℕ => (C+D*log n)/n) atTop (𝓝 0) := by
  have H : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := (tendsto_const_nhds (x:=C) |>.div_atTop tendsto_natCast_atTop_atTop).add
    ((H.comp tendsto_natCast_atTop_atTop).const_mul D)
  simpa only [mul_zero,add_zero,Function.comp_def,add_div,mul_div_assoc] using h

theorem grid_time_scaled (G : PathLaw stationary) {β h : ℝ} (rate : HasRate G.samples G.μ β)
    (hp : 0 < h) :
    Tendsto (fun n : ℕ => -log (survival G.samples G.μ (((n:ℝ)+2)*h)) / n)
      atTop (𝓝 (β*h)) := by
  let T := fun n : ℕ => ((n:ℝ)+2)*h
  have esc : Tendsto T atTop atTop :=
    tendsto_atTop.mpr fun b => by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (b/h)] with n hn
      exact (div_le_iff₀ hp).mp (hn.trans (by linarith))
  have lim : Tendsto (fun n : ℕ => T n / n) atTop (𝓝 h) := by
    have H := (tendsto_const_nhds (x:=2*h) |>.div_atTop tendsto_natCast_atTop_atTop).const_add h
    rw [add_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold T
    field_simp
  refine ((rate.2.comp esc).mul lim).congr ?_
  intro n
  change -log (survival G.samples G.μ (T n)) / T n * (T n/n) = _
  rw [←mul_div_assoc,div_mul_cancel₀ _ (show T n ≠ 0 by unfold T; positivity)]

theorem jumpRate_le (G : PathLaw stationary) {β h : ℝ} (rate : HasRate G.samples G.μ β)
    (hp : 0 < h) (hh : h ≤ 1/2) : jumpRate h ≤ β := by
  let f := fun k : ℕ => 2*k
  have esc : Tendsto f atTop atTop :=
    tendsto_atTop.mpr fun k => eventually_atTop.2 ⟨k,fun j hj => by unfold f; omega⟩
  have U := ((grid_time_scaled G rate hp).const_mul 2).add
    (grid_log_small (C:=log 4 + 4*log 3) (D:=4))
  rw [add_zero] at U
  suffices 2*h*jumpRate h ≤ 2*(β*h) by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*h)).mp
    linarith
  refine le_of_tendsto_of_tendsto ((jumpEntropy_limit hp hh).comp esc) (U.comp esc) ?_
  filter_upwards [esc.eventually_gt_atTop 0] with k hk
  let n := f k
  have np : 0 < n := hk
  have ne : Even n := ⟨k,two_mul _⟩
  have H := (grid_log_bounds G np ne hp).1
  have tp : 0 < ((n:ℝ)+2)*h := by positivity
  have A := log_le_log (sech_survival_pos G tp.le) (grid_survival_le G n hp)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast np
  have B := log_le_log (by positivity : 0 < (n:ℝ)+2) (show (n:ℝ)+2 ≤ 3*n by linarith)
  rw [log_mul (by norm_num) (by positivity)] at B
  change jumpEntropy h n ≤ 2 * (-log (survival G.samples G.μ (((n:ℝ)+2)*h))/n) +
    (log 4 + 4*log 3 + 4*log n)/n
  rw [←mul_div_assoc,←add_div,le_div_iff₀ (by positivity)]
  linarith

theorem sech_rate_lower (G : PathLaw stationary) {β : ℝ} (rate : HasRate G.samples G.μ β) :
    3/16 ≤ β := by
  refine le_of_tendsto jumpRate_limit ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with h hp hs using
    jumpRate_le G rate hp (le_of_lt hs)

#print axioms sech_rate_lower
end KiwiLean.R033
