import KiwiLean.R033.CenteredStationaryUpper
import KiwiLean.R033.AtomPrefactor

/-! Any exponent strictly below the four-window exponent kills the
weighted probability of an everywhere negative polynomial of full degree. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem centered_negative_vanish (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    (G : PathLaw stationary) {β : ℝ} (rate : HasRate G.samples G.μ β)
    {ε : ℝ} (ep : 0 < ε) :
    Tendsto (fun k : ℕ => degreeWeight (4*β-ε) k *
      (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree (2*k))) atTop (𝓝 0) := by
  obtain ⟨C,cp,upper⟩ := centered_stationary_upper ν H m0 m2 hg mom G
  let T (k : ℕ) := log (terminalScale (2*k)) - log 2
  let p := survival G.samples G.μ
  have grow : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id
  have ht : Tendsto T atTop atTop :=
    tendsto_atTop.2 fun b => by
      filter_upwards [(tendsto_log_atTop.comp (terminalScale_tendsto.comp grow)).eventually_ge_atTop
        (b+log 2)] with k hk
      exact le_sub_iff_add_le.mpr hk
  have small := (rate.2.comp ht).eventually (Ioi_mem_nhds (show β-ε/8 < β by linarith))
  let A := exp (|4*β-ε| * log 2)
  have pay : Tendsto (fun k => exp (-(ε/2)*T k)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (by linarith))
  have vanish := pay.const_mul (C*A)
  rw [mul_zero] at vanish
  refine squeeze_zero' (Eventually.of_forall fun k =>
    mul_nonneg (by unfold degreeWeight; positivity) measureReal_nonneg) ?_ vanish
  filter_upwards [small,ht.eventually rate.1,ht.eventually_gt_atTop 0,grow.eventually upper]
    with k sk ps tp up
  change β-ε/8 < -log (p (T k))/T k at sk
  have P : p (T k) ≤ exp (-(β-ε/8)*T k) := by
    refine (log_le_iff_le_exp ps).mp ?_
    linarith only [(lt_div_iff₀ tp).mp sk]
  have np : 0 < (k:ℝ)+1 := by positivity
  have lo : (k:ℝ)+1 ≤ terminalScale (2*k) := by
    unfold terminalScale
    exact_mod_cast (show k+1 ≤ terminalCut (2*k)+2 by unfold terminalCut; omega)
  have hi : terminalScale (2*k) ≤ 2*((k:ℝ)+1) := by
    unfold terminalScale
    exact_mod_cast (show terminalCut (2*k)+2 ≤ 2*(k+1) by unfold terminalCut; omega)
  have bound : |log ((k:ℝ)+1) - T k| ≤ log 2 := by
    have a := log_le_log np lo
    have b := log_le_log (np.trans_le lo) hi
    rw [log_mul (by norm_num) np.ne'] at b
    unfold T
    exact abs_le.mpr ⟨by linarith [log_nonneg (show (1:ℝ) ≤ 2 by norm_num)],by linarith⟩
  have err := (le_abs_self ((log ((k:ℝ)+1) - T k)*(4*β-ε))).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right bound (abs_nonneg _)))
  apply (mul_le_mul_of_nonneg_left ((up (by exact ⟨k,by omega⟩)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ps.le P 4) cp.le))
      (show 0 ≤ degreeWeight (4*β-ε) k by unfold degreeWeight; positivity)).trans
  rw [mul_left_comm, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ cp.le
  unfold degreeWeight A
  rw [rpow_def_of_pos np,←Real.exp_nat_mul,←exp_add,←exp_add]
  apply exp_le_exp.mpr
  push_cast
  linarith only [err]

#print axioms centered_negative_vanish
end KiwiLean.R033
