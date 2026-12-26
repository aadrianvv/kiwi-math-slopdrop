import KiwiLean.R406.SchottkyChart
import KiwiLean.R406.SchottkySharp

/-! One unit of translation in a zero-free and one-free strip costs the sharp exponential rate up to arbitrary slack. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

open Scaling

theorem choose_radius {ρ c : ℝ} (p : 0 < ρ) (cp : ρ < c) :
    ∃ r : ℝ, step ρ < r ∧ r < 1 ∧ (r+step ρ)/(r-step ρ) < Real.exp c := by
  have b := (step_bounds p).2
  have e : (1+step ρ)/(1-step ρ) < Real.exp c := by
    rw [step_price p]
    exact Real.exp_lt_exp.mpr cp
  have ct : ContinuousAt (fun r : ℝ => (r+step ρ)/(r-step ρ)) 1 :=
    (continuousAt_id.add_const _).div (continuousAt_id.sub_const _) (sub_pos.mpr b).ne'
  have t := (ct.eventually (gt_mem_nhds e)).filter_mono (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from
    nhdsWithin_le_nhds)
  obtain ⟨r,h,l,k⟩ := (t.and (((show ∀ᶠ t : ℝ in 𝓝 1, step ρ < t from lt_mem_nhds b).filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin)).exists
  exact ⟨r,l,k,h⟩

theorem strip_step {ρ a c : ℝ} (p : 0 < ρ) (e : ρ*a = Real.pi/2) (cp : ρ < c) :
    ∃ C : ℝ, ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (strip a) →
      (∀ z ∈ strip a, F z ≠ 0 ∧ F z ≠ 1) → ∀ x : ℝ,
      |height (F ↑(x+1))| ≤ max C (Real.exp c * |height (F x)|) := by
  obtain ⟨r,sr,r1,rc⟩ := choose_radius p cp
  have sp := (step_bounds p).1
  refine ⟨loss r 1, fun F d n x => ?_⟩
  have m := stripMap_mem p e x
  have a := sharp (sp.trans sr) r1 (d.comp (stripMap_diff ρ x) m)
    (fun z hz => n _ (m hz)) (z := step ρ) (by rwa [norm_real,Real.norm_eq_abs,abs_of_pos sp])
  simp only [Function.comp_apply,stripMap_step p,stripMap_zero,norm_real,Real.norm_eq_abs,
    abs_of_pos sp] at a
  exact a.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_right rc.le (abs_nonneg _)))

end Schottky
end KiwiLean.R406
