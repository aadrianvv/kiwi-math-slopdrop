import KiwiLean.R007.OrdinarySumLoad
import KiwiLean.R007.OrdinaryEntranceCapRead

/-! A standard normal obtained from the third sheet, exactly independent
of a fixed entrance packet and with the limiting physical variance. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal RealInnerProductSpace Topology

def sumUnit (m : ℕ) (M : ℝ) : Driving := ‖sumTail m M‖⁻¹ • sumTail m M

def sumAmplitude (θ : ℝ) : ℝ := sqrt 2 * sqrt (clock θ)

theorem sumAmplitude_pos {θ : ℝ} (tp : 0 < θ) : 0 < sumAmplitude θ :=
  mul_pos (by positivity) (sqrt_pos.mpr (clock_positive tp))

theorem sum_unit_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {m j : ℕ} {M : ℝ} (pos : 0 < ‖sumTail m M‖) (early : 2^j ≤ sumStart m + 1) :
    MeasurePreserving (fun z => (sheetRead J (entranceLoad j) z, J (sumUnit m M) z)) P
      ((P.map (sheetRead J (entranceLoad j))).prod (gaussianReal 0 1)) := by
  have E : log ((2:ℝ)^j) ≤ log ((sumStart m : ℝ) + 1) :=
    log_le_log (by positivity) (by exact_mod_cast early)
  have or (i : EntranceCellIndex j) : ⟪entranceLoad j i, sumTail m M⟫ = (0:ℝ) := by
    rw [sumTail, real_inner_smul_right]
    have h := entrance_load_supported E i
    rw [disjoint_sheet_inner h (finite_cell_log_support _)
      (Set.disjoint_left.mpr fun _ a b => (not_lt_of_ge a.2 b.1)),mul_zero]
  exact (exported_reserve_standard J law (entranceLoad j) (sumTail m M) pos or).1

theorem sum_sensor_error {m : ℕ → ℕ} {M : ℕ → ℝ} {θ : ℝ}
    (ml : Tendsto m atTop atTop) (mp : ∀ n, 0 < M n)
    (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ)) (tp : 0 < θ) :
    Tendsto (fun n => ‖sqrt 2 • sumFull (m n) (M n) -
      sumAmplitude θ • sumUnit (m n) (M n)‖) atTop (𝓝 0) := by
  have large := tendsto_atTop_mono' atTop cap (tendsto_natCast_atTop_atTop.comp ml)
  have low := sumStart_small mp large cap
  have top := sum_tail_limit mp large cap heat tp
  have small : Tendsto (fun n => sqrt 2 * (2 * sqrt ((sumStart (m n) : ℝ) / M n) +
      |‖sumTail (m n) (M n)‖ - sqrt (clock θ)|)) atTop (𝓝 0) := by
    simpa only [sqrt_zero,mul_zero,sub_self,abs_zero,add_zero] using
      ((low.sqrt.const_mul 2).add (top.sub_const (sqrt (clock θ))).abs).const_mul (sqrt 2)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ small
  filter_upwards [ml.eventually_gt_atTop 0, cap,
    top.eventually (lt_mem_nhds (sqrt_pos.mpr (clock_positive tp)))] with n hm lim hn
  let v := sumTail (m n) (M n)
  have vp : 0 < ‖v‖ := hn
  have close : ‖v - sqrt (clock θ) • sumUnit (m n) (M n)‖ = |‖v‖ - sqrt (clock θ)| := by
    have e : ‖v‖ • sumUnit (m n) (M n) = v := by
      unfold sumUnit
      rw [smul_smul, mul_inv_cancel₀ vp.ne', one_smul]
    have u : ‖sumUnit (m n) (M n)‖ = 1 := by
      rw [sumUnit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr vp), inv_mul_cancel₀ vp.ne']
    nth_rw 1 [← e]
    rw [← sub_smul, norm_smul, u, mul_one, Real.norm_eq_abs]
  rw [sumAmplitude, ← smul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ v _).trans
    (add_le_add (sum_start_cost hm (mp n) lim) close.le)

theorem sum_full_read {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (m : ℕ) (M : ℝ) :
    ⇑(J (sumFull m M)) =ᵐ[P] fun z => sumRead J m M z / sqrt M := by
  let s := Finset.Icc 1 m
  let a := fun i => cellSD (physicalSeedHeat m M i)
  let g := fun i => a i • J (logCell i)
  have eq : J (sumFull m M) = (sqrt M)⁻¹ • ∑ i ∈ s, g i := by
    have en : Finset.Ico 1 (m + 1) = s := by
      ext i
      simp only [s,Finset.mem_Ico,Finset.mem_Icc,Nat.lt_succ_iff]
    simp only [sumFull, en, finiteCellLoad, g, a, map_smul, map_sum]
  have r (i : ℕ) : ⇑(g i) =ᵐ[P] fun z => a i * J (logCell i) z := Lp.coeFn_smul _ _
  rw [eq]
  filter_upwards [Lp.coeFn_smul (sqrt M)⁻¹ (∑ i ∈ s, g i), Lp.coeFn_finsetSum s g,
      ae_all_iff.mpr r] with z h b c
  rw [h,Pi.smul_apply,smul_eq_mul,b,Finset.sum_apply,div_eq_inv_mul]
  exact congrArg ((sqrt M)⁻¹ * ·) (sum_congr rfl fun i _ => c i)

#print axioms sum_unit_law
#print axioms sum_sensor_error
end KiwiLean.R007.Gaussian
