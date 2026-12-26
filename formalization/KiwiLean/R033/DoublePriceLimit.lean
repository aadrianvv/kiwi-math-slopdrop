import KiwiLean.R033.DoubleCapLimit
import KiwiLean.R033.DoubleUniformCap
import KiwiLean.R033.ExteriorStationaryRatio
import KiwiLean.R033.SechRate

/-! The normalized mass of a joined pair converges along any growing sequence of intervals. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem double_price_limit (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {l : ℕ → ℝ} {K : ℕ → ℕ} (wide : ∀ n, l n ≤ reverseClock 0 1)
    (cover : ∀ n, reverseClock 0 (K n) ≤ l n) (grow : Tendsto l atTop atBot) :
    ∃ b : ℝ, Tendsto (fun n => survival G.samples G.μ (2*(-l n)) /
      (exteriorPrice F (l n) (K n) 0)^2) atTop (𝓝 b) := by
  apply limit_by_outer_bounds
  intro ε ep
  obtain ⟨j,hj⟩ := double_uniform_cap F G ε ep
  obtain ⟨b,hb⟩ := double_cap_limit F G wide cover grow
    (joinWidth_nonneg (Nat.cast_nonneg j))
  refine ⟨_,_,hb.add_const ε,Eventually.of_forall fun n => ?_⟩
  rw [← double_pass_mass F G (wide n) (cover n)]
  exact ⟨hj (wide n) (cover n),add_le_add (div_le_div_of_nonneg_right
    (measureReal_mono inter_subset_left) (sq_nonneg _)) le_rfl⟩

theorem sech_join_seq (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {u : ℕ → ℝ} (grow : Tendsto u atTop atTop) :
    ∃ b : ℝ, Tendsto (fun n => survival G.samples G.μ (2*u n) /
      (survival G.samples G.μ (u n))^2) atTop (𝓝 b) := by
  let l := fun n => min (-u n) (reverseClock 0 1)
  have wide (n) : l n ≤ reverseClock 0 1 := min_le_right ..
  have lo : Tendsto l atTop atBot := tendsto_atBot_mono (fun _ => min_le_left ..)
    (tendsto_neg_atTop_atBot.comp grow)
  choose K cover using fun n => ((reverseClock_small 0).eventually_le_atBot (l n)).exists
  obtain ⟨a,ha⟩ := double_price_limit F G wide cover lo
  obtain ⟨b,_,hb⟩ := exterior_stationary_ratio F G wide cover lo
  refine ⟨_,(ha.mul (hb.pow 2)).congr' ?_⟩
  filter_upwards [grow.eventually_ge_atTop (-(reverseClock 0 1))] with n hn
  have pos : 0 < exteriorPrice F (l n) (K n) 0 :=
    reverseWindow_mass F (wide n) (cover n) continuous_const (fun _ _ => le_rfl)
  have e : -l n = u n := by
    unfold l
    rw [min_eq_left (by linarith : -u n ≤ reverseClock 0 1),neg_neg]
  simp only [e,div_pow]
  field_simp

#print axioms sech_join_seq
end KiwiLean.R033
