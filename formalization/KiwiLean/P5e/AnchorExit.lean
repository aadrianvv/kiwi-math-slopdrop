import KiwiLean.P5e.RestartWindow
import KiwiLean.P5e.RestartHit
import Mathlib.Tactic.Ring

/-! The horizontal tube only needs to reach the quadrant at time one
and to clear the horizontal threshold at every nonnegative height.
The first hit is then in the test window and has the desired height. -/
namespace KiwiLean.P5e.Bonus
open Restart
open scoped NNReal ENNReal
noncomputable section

theorem window_time {u r v : ℝ≥0} (hr : 0 < r) (hu : u ≤ v) (hv : v ≤ u+r) :
    ∃ t : ↥unitInterval, u + r*time t = v := by
  have ht : (v-u)/r ≤ 1 :=
    (div_le_one₀ hr).mpr (tsub_le_iff_right.mpr (by rwa [add_comm]))
  let t : ↥unitInterval := ⟨((v-u)/r:ℝ≥0),((v-u)/r).property,by exact_mod_cast ht⟩
  refine ⟨t,?_⟩
  change u + r*((v-u)/r) = v
  rw [mul_div_cancel₀ _ hr.ne',add_tsub_cancel_of_le hu]

theorem normalized_coord (x : Path) (u : ℝ≥0) {r : ℝ≥0} {R : ℝ}
    (hr : Real.sqrt (r:ℝ) = R) (t : ↥unitInterval) (c : Fin 2) :
    (x u c - 1)/R + normWindow r (shift x u) t c = (x (u + r*time t) c - 1)/R := by
  rw [normWindow_apply,shift_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,hr]
  ring

theorem exit_on_shift {x : Path} {u r : ℝ≥0} {R L : ℝ}
    (hu : (u:ℝ≥0∞) < entrance x) (hR : 0 < R) (hr : Real.sqrt (r:ℝ) = R)
    (hend : ∀ c, 0 ≤ (x u c - 1)/R + normWindow r (shift x u) 1 c)
    (hcross : ∀ t : ↥unitInterval, 0 ≤ (x u 1 - 1)/R + normWindow r (shift x u) t 1 →
      L ≤ (x u 0 - 1)/R + normWindow r (shift x u) t 0) :
    entrance x ≠ ∞ ∧ L*R ≤ x (entrance x).toNNReal 0 - 1 := by
  have hq : x (u+r) ∈ Q := by
    intro c
    have hc := hend c
    rw [normalized_coord x u hr,time_one,mul_one,le_div_iff₀ hR,zero_mul] at hc
    exact sub_nonneg.mp hc
  have hle : entrance x ≤ (↑(u+r):ℝ≥0∞) := hit_le hq
  have hf := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hp : 0 < r := by
    have hh := Real.sqrt_pos.mp (show 0 < Real.sqrt (r:ℝ) by rwa [hr])
    exact_mod_cast hh
  rw [← ENNReal.coe_toNNReal hf] at hu hle
  obtain ⟨t,ht⟩ := window_time hp (ENNReal.coe_lt_coe.mp hu).le (ENNReal.coe_le_coe.mp hle)
  have he : 1 ≤ x (entrance x).toNNReal 1 := hit_mem Q_closed hf 1
  have hy : 0 ≤ (x u 1 - 1)/R + normWindow r (shift x u) t 1 := by
    rw [normalized_coord x u hr,ht]
    exact div_nonneg (sub_nonneg.mpr he) hR.le
  have hx := hcross t hy
  rw [normalized_coord x u hr,ht,le_div_iff₀ hR] at hx
  exact ⟨hf,hx⟩

#print axioms exit_on_shift
end
end KiwiLean.P5e.Bonus