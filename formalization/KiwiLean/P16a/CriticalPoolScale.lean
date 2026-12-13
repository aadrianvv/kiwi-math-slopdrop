module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Scale comparisons for the critical-range prime construction. -/

@[expose] public section
namespace KiwiLean.P16a.Critical.Pool
noncomputable section
open Real Filter Topology

def W (L : ℝ) := √(L*log L)
def arity (c L : ℝ) := ⌊(2/c)*(L/W L)⌋₊
def center (c L : ℝ) := L / arity c L

variable {c : ℝ}

theorem w_pos {L : ℝ} (h : 1 < L) : 0 < W L :=
  sqrt_pos_of_pos (mul_pos (zero_lt_one.trans h) (log_pos h))

theorem w_large : Tendsto W atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop)

theorem scale_large : Tendsto (fun L : ℝ => L / W L) atTop atTop := by
  have hh : Tendsto (fun L : ℝ => W L / L) atTop (𝓝 0) := by
    have hu := isLittleO_log_id_atTop.tendsto_div_nhds_zero.sqrt
    rw [sqrt_zero] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with L hL
    have hp := zero_lt_one.trans hL
    have hl := log_pos hL
    dsimp only [W,id_eq]
    rw [sqrt_div hl.le, sqrt_mul hp.le]
    field_simp
    rw [sq_sqrt hp.le]
  have hu : Tendsto (fun L : ℝ => W L / L) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hh,?_⟩
    filter_upwards [eventually_gt_atTop 1] with L hL
    exact div_pos (w_pos hL) (zero_lt_one.trans hL)
  simpa only [Pi.inv_def,inv_div] using hu.inv_tendsto_nhdsGT_zero

theorem arity_large (hc : 0 < c) : Tendsto (arity c) atTop atTop :=
  tendsto_nat_floor_atTop.comp (scale_large.const_mul_atTop (by positivity : 0 < 2/c))

theorem arity_scale (hc : 0 < c) :
    Tendsto (fun L => (arity c L:ℝ) * log L / W L) atTop (𝓝 (2/c)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ 2/c)).comp scale_large
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with L hL
  have hw := w_pos hL
  have hp := zero_lt_one.trans hL
  have hl := log_pos hL
  change (arity c L:ℝ) / (L/W L) = _
  rw [div_div_eq_mul_div]
  field_simp
  rw [W,sq_sqrt (mul_pos hp hl).le,mul_assoc]

theorem center_scale (hc : 0 < c) :
    Tendsto (fun L => center c L / W L) atTop (𝓝 (c/2)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ 2/c)).comp scale_large
  have hi := h.inv₀ (by positivity)
  rw [inv_div] at hi
  refine hi.congr' (Eventually.of_forall fun L => ?_)
  change ((arity c L:ℝ)/(L/W L))⁻¹ = L / arity c L / W L
  rw [inv_div, div_right_comm]

theorem center_large (hc : 0 < c) : Tendsto (center c) atTop atTop := by
  have h := w_large.atTop_mul_pos (by positivity) (center_scale hc)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with L hL
  exact mul_div_cancel₀ _ (w_pos hL).ne'

theorem arity_small (hc : 0 < c) :
    Tendsto (fun L => (arity c L:ℝ)/W L) atTop (𝓝 0) := by
  refine ((arity_scale hc).div_atTop tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with L hL
  rw [div_right_comm,mul_div_cancel_right₀ _ (log_pos hL).ne']

theorem log_center (hc : 0 < c) :
    Tendsto (fun L => log (center c L) / log L) atTop (𝓝 (1/2)) := by
  have hh := ((center_scale hc).log (by positivity)).div_atTop tendsto_log_atTop
  have hu := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop).const_add 1).div_const 2
  rw [add_zero] at hu
  have ht := hh.add hu
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1, (center_large hc).eventually_gt_atTop 0] with L hL hm
  have hp := zero_lt_one.trans hL
  have hl := log_pos hL
  rw [log_div hm.ne' (w_pos hL).ne', W, log_sqrt (mul_pos hp hl).le, log_mul hp.ne' hl.ne']
  dsimp only [Function.comp_apply,id_eq]
  field_simp
  ring

theorem log_arity (hc : 0 < c) :
    Tendsto (fun L => log (arity c L) / log L) atTop (𝓝 (1/2)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (log_center hc)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1, (arity_large hc).eventually_gt_atTop 0] with L hL hr
  have hp := zero_lt_one.trans hL
  rw [center, log_div hp.ne' (by positivity), sub_div, div_self (log_pos hL).ne',sub_sub_cancel]

end
end KiwiLean.P16a.Critical.Pool
