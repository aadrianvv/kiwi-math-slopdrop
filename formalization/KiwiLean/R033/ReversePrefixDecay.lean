import KiwiLean.R033.ReverseGaussianLaw
import KiwiLean.R033.ReverseRemoteProposal

/-! Every standard Gaussian prefix has the one-sided decay needed for
resampling, by transport from a single Brownian frequency window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem brownian_window_remote (F : FBM.{0} (1/2)) {s b : ℝ} (ab : exp s < b) (w : F.Ω) :
    ∃ n : ℕ, ∀ t ≤ s - n, brownianPulse F ab.le t w ≤ exp ((t-s)/2) := by
  let a := exp s
  let M := ‖F.block (b-a) w‖
  let D := sqrt 2 * M / sqrt a
  have ap : 0 < a := exp_pos _
  obtain ⟨n,nd⟩ := exists_nat_ge D
  refine ⟨n+1,fun t ht => ?_⟩
  have ts : t < s := lt_of_le_of_lt ht (sub_lt_self _ (by positivity))
  have bound : |brownianPulse F ab.le t w| ≤ pulse t a*M := by
    rw [brownianPulse_physical F ab]
    apply primitiveOutput_le ab.le t _ ((F.paths w).comp (continuous_id.sub continuous_const))
    intro y hy
    change |F.B (y-exp s) w| ≤ M
    rw [← F.block_rescale (sub_pos.mpr ab) (sub_nonneg.mpr hy.1) (sub_le_sub_right hy.2 a)]
    exact (F.block (b-a) w).norm_coe_le_norm _
  have B := normalized_pulse_bound ap t
  rw [show log a = s from log_exp _,blockProfile,ite_eq_right (not_le.mpr ts)] at B
  have up : D ≤ exp (3*(s-t)/2) := by
    refine nd.trans ((show (n:ℝ) ≤ 3*(s-t)/2+1 from ?_).trans (add_one_le_exp _))
    push_cast at ht
    linarith only [ht,ts]
  calc
    _ ≤ _ := (le_abs_self _).trans bound
    _ ≤ D * exp (-2*(s-t)) := by
      unfold D
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (sqrt_pos_of_pos ap)).mpr
      exact le_trans (le_of_eq (by ring : _ = pulse t a * sqrt a * M))
        ((mul_le_mul_of_nonneg_right B (norm_nonneg _)).trans_eq (by unfold M; ring))
    _ ≤ _ := (mul_le_mul_of_nonneg_right up (exp_pos _).le).trans_eq (by
      rw [← exp_add]
      congr 1
      ring)

theorem StandardReversePrefix.remote (F : FBM.{0} (1/2))
    {γ : ∀ m, Measure (ReverseHead m)} [∀ m, IsProbabilityMeasure (γ m)]
    {s hi : ℝ} (std : StandardReversePrefix γ s hi) (le : s ≤ hi) {m : ℕ} (hm : 0 < m) :
    ∀ᵐ w ∂γ m, ∃ d : ℝ, w ∈ remotePrefix m (reverseClock s m) d := by
  let u := reverseClock s m
  have ab : exp u < exp hi := lt_of_lt_of_le (by linarith only [exp_pos u]) (reverseClock_wide le hm)
  let Q := brownianWindow F (exp_pos _) ab
  let B := fun n : ℕ => {y : C(ℝ,ℝ) | ∀ t ≤ u-n, y t ≤ exp ((t-u)/2)}
  have me (n : ℕ) : MeasurableSet (B n) := by
    simp only [B,ofPred_forall]
    exact (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const).measurableSet
  have ae : ∀ᵐ y ∂Q.μ.map Q.path, y ∈ ⋃ n, B n := by
    apply (ae_map_iff Q.path_meas.aemeasurable (MeasurableSet.iUnion me)).mpr
    exact ae_of_all _ fun w => mem_iUnion.mpr (brownian_window_remote F ab w)
  rw [Q.path_law_unique (std.law hm)] at ae
  filter_upwards [ae_of_ae_map (std.law hm).path_meas.aemeasurable ae] with w hw
  obtain ⟨n,hn⟩ := mem_iUnion.mp hw
  exact ⟨n,hn⟩

#print axioms StandardReversePrefix.remote
end KiwiLean.R033
