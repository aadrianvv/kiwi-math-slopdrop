import KiwiLean.S0003.NewtonShell
import KiwiLean.S0003.NewtonPositive
import KiwiLean.S0003.NewtonCapacity

/-! Exact normalization for the capacity of a Euclidean ball. The
open-ball lower energy bound follows by pairing with the uniform
sphere. Dilation then deals with arbitrary closed balls, including
measures concentrated on the boundary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ} (hd : 3 ≤ d)
include hd

lemma open_ball_lower (x : Space d) (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (e : ∀ᵐ w ∂μ, dist w x < 1) : 1 ≤ energy μ := by
  let _ : NeZero d := ⟨by omega⟩
  have H := (newton_positive hd μ (surfaceLaw x)).trans
    (add_le_add le_rfl (surface_energy_le hd x))
  rw [surface_interaction hd x μ e] at H
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp H

lemma ball_energy (x : Space d) {r : ℝ} (rp : 0 < r)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (e : ∀ᵐ w ∂μ, w ∈ Metric.closedBall x r) :
    ENNReal.ofReal ((r^(d-2))⁻¹) ≤ energy μ := by
  have H : Tendsto (fun s : ℝ => ENNReal.ofReal ((s^(d-2))⁻¹))
      (𝓝[>] r) (𝓝 (ENNReal.ofReal ((r^(d-2))⁻¹))) :=
    ENNReal.tendsto_ofReal (((tendsto_id.mono_left nhdsWithin_le_nhds) : Tendsto (fun y : ℝ => y) (𝓝[>] r) (𝓝 r)).pow (d-2) |>.inv₀ (pow_pos rp _).ne')
  apply le_of_tendsto H
  filter_upwards [self_mem_nhdsWithin] with s h
  have sp := rp.trans (show r < s from h)
  let f := fun y : Space d => s⁻¹ • y
  have m : Measurable f := by unfold f; fun_prop
  have _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance
  have C : ∀ᵐ w ∂μ.map f, dist w (f x) < 1 := by
    apply (ae_map_iff m.aemeasurable
      (show MeasurableSet {w | dist w (f x) < 1} from Metric.isOpen_ball.measurableSet)).mpr
    filter_upwards [e] with w hw
    change dist (s⁻¹ • w) (s⁻¹ • x) < 1
    rw [dist_scale sp,div_lt_one sp]
    exact (Metric.mem_closedBall.mp hw).trans_lt h
  have L := open_ball_lower hd (f x) _ C
  have W := scale_energy hd (inv_pos.mpr sp) μ
  rw [inv_pow] at W
  exact (le_mul_of_one_le_right bot_le L).trans W.le

theorem capacity_ball (x : Space d) {r : ℝ} (rp : 0 < r) :
    capacity (Metric.closedBall x r) = ENNReal.ofReal (r^(d-2)) := by
  apply le_antisymm
  · refine iSup_le fun μ => iSup_le fun p => iSup_le fun e => ?_
    have B := ENNReal.inv_le_inv.mpr (ball_energy hd x rp μ e)
    rwa [ENNReal.ofReal_inv_of_pos (pow_pos rp _),inv_inv,← one_div (energy μ)] at B
  obtain ⟨c,_,K⟩ := two_ball_capacity hd
  simpa using K x x r rp

theorem surface_minimal (x : Space d) : energy (surfaceLaw x) = 1 := by
  let _ : NeZero d := ⟨by omega⟩
  refine le_antisymm (surface_energy_le hd x) ?_
  have Q : ∀ᵐ w ∂surfaceLaw x, w ∈ Metric.closedBall x 1 :=
    (surface_full x).mono fun w e => Metric.mem_closedBall.mpr (by rw [dist_eq_norm,e])
  simpa using ball_energy hd x zero_lt_one _ Q

end Newton
end KiwiLean.S0003
