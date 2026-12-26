import KiwiLean.R406.DiskChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A unit horizontal step in a strip, parametrized by the disk with the correct hyperbolic distortion. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

open Scaling

def step (ρ : ℝ) := (Real.exp ρ-1)/(Real.exp ρ+1)
def stripMap (ρ x : ℝ) (z : ℂ) := (x:ℂ) + log (cayley z) / ρ

theorem step_bounds {ρ : ℝ} (p : 0 < ρ) : 0 < step ρ ∧ step ρ < 1 := by
  have hp := Real.one_lt_exp_iff.mpr p
  unfold step
  exact ⟨div_pos (by linarith) (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩

theorem step_price {ρ : ℝ} (p : 0 < ρ) :
    (1+step ρ)/(1-step ρ) = Real.exp ρ := by
  have h := (step_bounds p).2
  rw [div_eq_iff (sub_pos.mpr h).ne']
  unfold step
  field_simp
  ring

theorem stripMap_step {ρ : ℝ} (p : 0 < ρ) (x : ℝ) :
    stripMap ρ x (step ρ) = ↑(x+1) := by
  have e : cayley (step ρ) = exp (ρ:ℂ) := by
    rw [←ofReal_exp,←step_price p]
    simp [cayley]
  rw [stripMap,e,log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]),
    div_self (ofReal_ne_zero.mpr p.ne'),ofReal_add,ofReal_one]

theorem stripMap_zero (ρ x : ℝ) : stripMap ρ x 0 = x := by simp [stripMap,cayley]

theorem stripMap_mem {ρ a : ℝ} (p : 0 < ρ) (e : ρ*a = Real.pi/2) (x : ℝ) :
    MapsTo (stripMap ρ x) (ball (0:ℂ) 1) (strip a) := by
  intro z hz
  change |(stripMap ρ x z).im| < a
  rw [stripMap,add_im,ofReal_im,zero_add,div_ofReal_im,log_im,abs_div,abs_of_pos p,
    div_lt_iff₀ p,mul_comm,e]
  exact abs_arg_lt_pi_div_two_iff.mpr (Or.inl (cayley_right hz))

theorem stripMap_diff (ρ x : ℝ) :
    DifferentiableOn ℂ (stripMap ρ x) (ball 0 1) := by
  have d : DifferentiableOn ℂ cayley (ball 0 1) := by
    unfold cayley
    exact ((differentiableOn_id (𝕜 := ℂ)).const_add 1).div
      ((differentiableOn_id (𝕜 := ℂ)).const_sub 1) (fun z hz => by
        intro h
        have b : (1:ℂ) = z := sub_eq_zero.mp h
        rw [←b] at hz
        simp at hz)
  exact ((d.clog (fun _ hz => Or.inl (cayley_right hz))).div_const _).const_add _

end Schottky
end KiwiLean.R406
