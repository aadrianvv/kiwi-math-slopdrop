import KiwiLean.R007.OrdinaryAreaSumCoupling
import KiwiLean.R007.PhysicalClockLimit

/-! Drop the sublinear part of the unretained sum sheet containing all
frozen packets. Its remaining cells have exactly the physical variance
clock and are disjoint from any fixed entrance mark. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal RealInnerProductSpace Topology

def sumStart (m : ℕ) := min m (2 * Nat.sqrt m)

theorem sumStart_large : Tendsto sumStart atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (k^2)] with m h s
  exact le_min h ((Nat.le_sqrt'.mpr s).trans (by omega))

theorem sumStart_small {m : ℕ → ℕ} {M : ℕ → ℝ} (mp : ∀ n, 0 < M n)
    (large : Tendsto M atTop atTop) (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n) :
    Tendsto (fun n => (sumStart (m n) : ℝ) / M n) atTop (𝓝 0) := by
  have H : Tendsto (fun n => 2 / sqrt (M n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp large)
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (mp n).le) _ H
  filter_upwards [cap] with n lim
  have hs : (Nat.sqrt (m n) : ℝ) ≤ sqrt (M n) := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) (mp n).le).mpr
    exact (show (Nat.sqrt (m n) : ℝ) ^ 2 ≤ m n by exact_mod_cast Nat.sqrt_le' _).trans lim
  have a : (sumStart (m n) : ℝ) ≤ 2 * (Nat.sqrt (m n) : ℝ) := by
    exact_mod_cast (min_le_right (m n) (2 * Nat.sqrt (m n)))
  rw [div_le_div_iff₀ (mp n) (sqrt_pos.mpr (mp n))]
  calc
    _ ≤ 2 * sqrt (M n) * sqrt (M n) :=
      mul_le_mul_of_nonneg_right (by linarith only [a, hs]) (sqrt_nonneg _)
    _ = _ := by rw [mul_assoc, mul_self_sqrt (mp n).le]

def sumTail (m : ℕ) (M : ℝ) : Driving :=
  (sqrt M)⁻¹ • finiteCellLoad (Finset.Ico (sumStart m + 1) (m + 1)) (fun i => cellSD (i / M))

def sumFull (m : ℕ) (M : ℝ) : Driving :=
  (sqrt M)⁻¹ • finiteCellLoad (Finset.Ico 1 (m + 1)) (fun i => cellSD (physicalSeedHeat m M i))

theorem sum_tail_kernel {m : ℕ} (hm : 0 < m) (M : ℝ) {j : ℕ}
    (hj : j ∈ Finset.Ico (sumStart m + 1) (m + 1)) : physicalSeedHeat m M j = (j : ℝ) / M := by
  obtain ⟨l,u⟩ := Finset.mem_Ico.mp hj
  have lo : 2 * Nat.sqrt m < j := by unfold sumStart at l; omega
  obtain ⟨⟨b,i⟩,rfl⟩ := (cellAddress_range hm j).mpr ⟨by omega, Nat.lt_succ_iff.mp u⟩
  have cnt := (packet_limits hm b).2.2.1
  change 2 * Nat.sqrt m < packetStart b + i.val at lo
  have high : m < dyadicFloor (packetStart b + i.val) ^ 2 := by
    rw [dyadic_floor_cell, ← Nat.sqrt_lt']
    omega
  exact ite_eq_right high.not_ge

theorem sum_start_cost {m : ℕ} (hm : 0 < m) {M : ℝ} (mp : 0 < M) (lim : (m : ℝ) ≤ M) :
    ‖sumFull m M - sumTail m M‖ ≤ 2 * sqrt ((sumStart m : ℝ) / M) := by
  let a := fun i => cellSD (physicalSeedHeat m M i)
  have bd (i : ℕ) (hi : i ∈ Finset.Ico 1 (sumStart m + 1)) : |a i| ≤ 2 := by
    obtain ⟨ip,up⟩ := Finset.mem_Ico.mp hi
    have le : sumStart m ≤ m := min_le_left _ _
    obtain ⟨⟨b,j⟩,rfl⟩ := (cellAddress_range hm i).mpr ⟨ip,by omega⟩
    change |cellSD (physicalSeedHeat m M (packetStart b + j.val))| ≤ 2
    rw [(physical_hybrid_coincide M b j).1, abs_of_pos (cell_sd_positive (hybrid_heat_pos mp b _))]
    have h := hybrid_heat_cap hm mp lim b j.isLt
    linarith only [h, (le_abs_self _).trans (cell_sd_cost (hybrid_heat_pos mp b j.val) h)]
  have split : finiteCellLoad (Finset.Ico 1 (m+1)) a =
      finiteCellLoad (Finset.Ico 1 (sumStart m + 1)) a +
      finiteCellLoad (Finset.Ico (sumStart m + 1) (m+1)) (fun i => cellSD (i / M)) := by
    have h := sum_Ico_consecutive (fun i => a i • logCell i)
      (Nat.succ_pos (sumStart m)) (Nat.succ_le_succ (show sumStart m ≤ m from min_le_left _ _))
    apply h.symm.trans
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [show a i = _ from congrArg cellSD (sum_tail_kernel hm M hi)]
  unfold sumFull sumTail
  rw [← smul_sub, split, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sqrt_pos.mpr mp)), sqrt_div (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (finite_cell_partial_norm (l := 0) bd)
    (inv_pos.mpr (sqrt_pos.mpr mp)).le).trans_eq (by ring)

theorem sum_tail_limit {m : ℕ → ℕ} {M : ℕ → ℝ} {θ : ℝ}
    (mp : ∀ n, 0 < M n) (large : Tendsto M atTop atTop)
    (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ)) (tp : 0 < θ) :
    Tendsto (fun n => ‖sumTail (m n) (M n)‖) atTop (𝓝 (sqrt (clock θ))) := by
  let V := fun n k => (∑ i ∈ range k, cellSD (((i:ℝ)+1) / M n)^2) / M n
  have low : Tendsto (fun n => V n (sumStart (m n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mp n).le)
      (fun n => ?_) (sumStart_small mp large cap)
    apply div_le_div_of_nonneg_right _ (mp n).le
    apply (sum_le_card_nsmul _ _ 1 ?_).trans_eq
    · simp
    intro i _
    have ip := div_pos (show (0 : ℝ) < i + 1 by positivity) (mp n)
    rw [physical_sinh_formula ip]
    exact (density_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ip.le) ip.le).trans_eq (by simp [varianceDensity, continuumSD])
  have total : Tendsto (fun n => V n (m n)) atTop (𝓝 (clock θ)) :=
    true_clock_limit M mp large m tp heat
  have sq : Tendsto (fun n => ‖sumTail (m n) (M n)‖^2) atTop (𝓝 (clock θ)) := by
    have L := total.sub low
    rw [sub_zero] at L
    apply L.congr
    intro n
    have ident (k : ℕ) : V n k = (∑ i ∈ Finset.Ico 1 (k+1), cellSD ((i:ℝ) / M n)^2) / M n := by
      simp only [V, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_comm 1]
    have split := sum_Ico_consecutive (fun i : ℕ => cellSD ((i:ℝ) / M n)^2)
      (Nat.succ_pos (sumStart (m n))) (Nat.succ_le_succ
        (show sumStart (m n) ≤ m n from min_le_left _ _))
    rw [sumTail, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, sq_sqrt (mp n).le,
        finite_cell_energy, ident, ident, ← sub_div, ← split, add_sub_cancel_left, div_eq_inv_mul]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using sq.sqrt

#print axioms sum_start_cost
#print axioms sum_tail_limit
end KiwiLean.R007.Gaussian
