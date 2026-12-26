import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! The large branch of the exact cover-time centering equation.
The constant A stands for the volume times the intensity constant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology

def balance (d : ℕ) (b : ℝ) : ℝ := b - d * log b

lemma balance_strict {d : ℕ} (hd : 0 < d) : StrictMonoOn (balance d) (Ici (d:ℝ)) := by
  intro x hx y _ h
  have dx : (d:ℝ) ≤ x := hx
  have xp : 0 < x := lt_of_lt_of_le (by positivity) dx
  have yp := xp.trans h
  have q : 1 < y/x := (one_lt_div xp).mpr h
  have lt := log_lt_sub_one_of_pos (zero_lt_one.trans q) q.ne'
  rw [Real.log_div yp.ne' xp.ne'] at lt
  have l := mul_lt_mul_of_pos_left lt (show 0 < (d:ℝ) by positivity)
  have m := mul_le_mul_of_nonneg_right dx (sub_nonneg.mpr q.le)
  have e : x * (y/x - 1) = y - x := by field_simp
  unfold balance
  linarith

lemma balance_ratio (d : ℕ) :
    Tendsto (fun b => balance d b / b) atTop (𝓝 1) := by
  have h : Tendsto (fun b : ℝ => log b / b) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub (h.const_mul (d:ℝ))
  rw [mul_zero, sub_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  simp [balance,sub_div, hb.ne', mul_div_assoc]

lemma balance_increases (d : ℕ) : Tendsto (balance d) atTop atTop := by
  have t := (balance_ratio d).pos_mul_atTop zero_lt_one
    (show Tendsto (fun b : ℝ => b) atTop atTop from tendsto_id)
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  exact div_mul_cancel₀ _ hb.ne'

def center (d : ℕ) (A r : ℝ) : ℝ := by
  classical
  exact if h : ∃ b : ℝ, (d:ℝ) ≤ b ∧ balance d b = d * log (1/r) + log A
    then h.choose else 0

lemma center_spec {d : ℕ} (hd : 0 < d) (A r : ℝ)
    (h : balance d d ≤ d * log (1/r) + log A) :
    (d:ℝ) ≤ center d A r ∧ balance d (center d A r) = d * log (1/r) + log A := by
  have cont : ContinuousOn (balance d) (Ici (d:ℝ)) := by
    refine continuousOn_id.sub (continuousOn_const.mul (continuousOn_id.log ?_))
    intro x hx
    exact (lt_of_lt_of_le (by positivity : 0 < (d:ℝ)) hx).ne'
  obtain ⟨x,hx,e⟩ := intermediate_value_Ici cont (balance_increases d) (mem_Ici.mpr h)
  have ex : ∃ b : ℝ, (d:ℝ) ≤ b ∧ balance d b = d * log (1/r) + log A :=
    ⟨x,hx,e⟩
  rw [center, dite_eq_left ex]
  exact ex.choose_spec

end KiwiLean.S0003
