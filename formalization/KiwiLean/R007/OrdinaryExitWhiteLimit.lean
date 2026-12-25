import KiwiLean.R007.ExitStencilWhiteLimit
import KiwiLean.R007.OrdinaryTrueExitKernel

/-! The two physical coefficients of the permanent thermal experiment
give the same fixed right observations along every convergent sequence
of modal temperatures and cuts. Only the original finite cell load is
used for each channel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.Switch.Low
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal Topology

def ordinaryExitCoeff (reserve : Bool) (m : ℕ) (M : ℝ) (i : ℕ) : ℝ :=
  if reserve then hybridReserveCoeff m M i else 1 + hybridOwnCoeff m M i

def ordinaryExitWeight (reserve : Bool) (m : ℕ) (M : ℝ) (k i : ℕ) : ℝ :=
  min 1 ((k : ℝ) / i) * ordinaryExitCoeff reserve m M i

def ordinaryExitLoad (reserve : Bool) (m : ℕ) (M ε : ℝ) (k : ℕ) : Driving :=
  exitStencilLoad (m+1) ε (ordinaryExitWeight reserve m M k)

theorem ordinary_exit_weight_kernel {m : ℕ} (hm : 0 < m) {M : ℝ} (mp : 0 < M) (lim : (m : ℝ) ≤ M)
    {ε : ℝ} (ep : 0 < ε) (big : 4 < (m : ℝ) * ε^2) (reserve : Bool) (k : ℕ)
    {j : ℕ} (hj : j ∈ exitRetainedIndices (m+1) ε) :
    ordinaryExitWeight reserve m M k j =
      exitKernel reserve (((m : ℝ)+1) / M) (k / ((m : ℝ)+1)) (j / ((m : ℝ)+1)) := by
  obtain ⟨lo,lt⟩ := retained_exit_bounds hj
  rw [Nat.cast_add,Nat.cast_one] at lo
  have jp : 0 < j := by
    exact_mod_cast (show 0 < (j : ℝ) from lt_of_lt_of_le (by positivity) lo)
  obtain ⟨⟨b,i⟩,rfl⟩ := (cellAddress_range hm j).mpr ⟨jp,Nat.lt_succ_iff.mp lt⟩
  have inWindow : ε * ((m : ℝ)+1) ≤ packetStart b + (i.val : ℝ) := by
    simpa only [cellAddress,Nat.cast_add] using lo
  have H := actual_macroscopic_row_kernel hm mp lim b i k ep big inWindow
  cases reserve with
  | false =>
    apply Eq.trans _ H.1
    simp only [ordinaryExitWeight,ordinaryExitCoeff,hybridOwnCoeff,cellAddress,rowWeight,
      Bool.false_eq_true,ite_false]
    ring
  | true =>
    apply Eq.trans _ H.2
    simp only [ordinaryExitWeight,ordinaryExitCoeff,hybridReserveCoeff,cellAddress,rowWeight,
      ite_true,mul_assoc]

theorem ordinary_exit_white_limit {m k : ℕ → ℕ} {M : ℕ → ℝ} {ε θ x : ℝ}
    (ml : Tendsto m atTop atTop) (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ)) (tp : 0 < θ)
    (cut : Tendsto (fun n => (k n : ℝ) / ((m n : ℝ)+1)) atTop (𝓝 x))
    (ep : 0 < ε) (reserve : Bool) (R : ℝ) :
    Tendsto (fun n => ‖ordinaryExitLoad reserve (m n) (M n) ε (k n) -
      whiteShift (log ((m n : ℝ)+1) - R) (exitLimitLoad reserve R ε θ x)‖) atTop (𝓝 0) := by
  have grow : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ml
  have Mtop : Tendsto M atTop atTop := tendsto_atTop_mono' atTop cap grow
  have one : Tendsto (fun n => 1 / M n) atTop (𝓝 0) := by
    simp only [one_div]
    exact Mtop.inv_tendsto_atTop
  have heat' : Tendsto (fun n => ((m n : ℝ)+1) / M n) atTop (𝓝 θ) := by
    simpa only [add_div,add_zero] using heat.add one
  have large : Tendsto (fun n => m n + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) ml
  have H := exit_stencil_white_limit ep tp reserve R large heat' cut
  apply H.congr'
  filter_upwards [cap,ml.eventually_gt_atTop 0,grow.eventually_gt_atTop (4/ε^2)] with n c p b
  have mp : 0 < M n := lt_of_lt_of_le (by exact_mod_cast p) c
  have big := (div_lt_iff₀ (sq_pos_of_pos ep)).mp b
  simp only [Nat.cast_add,Nat.cast_one,ordinaryExitLoad]
  congr 2
  unfold exitStencilLoad
  apply Finset.sum_congr rfl
  intro i hi
  rw [ordinary_exit_weight_kernel p mp c ep big reserve (k n) hi]

#print axioms ordinary_exit_weight_kernel
#print axioms ordinary_exit_white_limit
end KiwiLean.R007.Gaussian
