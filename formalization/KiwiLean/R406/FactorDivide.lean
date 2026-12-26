import KiwiLean.R406.FactorGrowth
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Divisibility of entire functions from a local estimate near every denominator zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Disk

theorem punctured {g : ℂ → ℂ} (dg : Differentiable ℂ g) (ne : ∃ a, g a ≠ 0)
    (w : ℂ) : ∀ᶠ z in 𝓝[≠] w, g z ≠ 0 := by
  rcases (dg.analyticAt w).eventually_eq_zero_or_eventually_ne_zero with e | e
  · obtain ⟨a,ha⟩ := ne
    have d : AnalyticOnNhd ℂ g univ := fun z _ => dg.analyticAt z
    exact (ha (d.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ w) e (mem_univ a))).elim
  · exact e

theorem divide {f g : ℂ → ℂ} (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (ne : ∃ a, g a ≠ 0)
    (b : ∀ w, g w = 0 → ∃ K : ℝ, ∀ᶠ z in 𝓝 w, ‖f z‖ ≤ K * ‖g z‖) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, h z * g z = f z := by
  classical
  let q := fun z => f z / g z
  let h := fun z => limUnder (𝓝[≠] z) q
  have good {z : ℂ} (hz : g z ≠ 0) : h z = q z :=
    ((df.continuous.continuousAt.div dg.continuous.continuousAt hz).continuousWithinAt
      (s := {z}ᶜ)).limUnder_eq
  refine ⟨h,?_,?_⟩
  · intro w
    by_cases hw : g w = 0
    · obtain ⟨K,bk⟩ := b w hw
      let S := {z | g z ≠ 0 ∧ ‖f z‖ ≤ K * ‖g z‖}
      have hs : insert w S ∈ 𝓝 w := insert_mem_nhds_iff.mpr
        ((punctured dg ne w).and (bk.filter_mono nhdsWithin_le_nhds))
      have d : DifferentiableOn ℂ q (insert w S \ {w}) := by
        intro z hz
        have a : z ∈ S := hz.1.resolve_left hz.2
        exact ((df z).div (dg z) a.1).differentiableWithinAt
      have bd : BddAbove (norm ∘ q '' (insert w S \ {w})) := by
        refine ⟨K,?_⟩
        rintro _ ⟨z,hz,rfl⟩
        have a : z ∈ S := hz.1.resolve_left hz.2
        change ‖f z / g z‖ ≤ K
        rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr a.1)]
        exact a.2
      refine ((differentiableOn_update_limUnder_of_bddAbove hs d bd).differentiableAt
        hs).congr_of_eventuallyEq ?_
      filter_upwards [hs] with z hz
      by_cases ze : z = w
      · subst z; simp [h]
      · rw [Function.update_of_ne ze]
        exact good (hz.resolve_left ze).1
    · refine ((df w).div (dg w) hw).congr_of_eventuallyEq ?_
      filter_upwards [dg.continuous.continuousAt.eventually_ne hw] with z hz
      exact good hz
  · intro z
    by_cases hz : g z = 0
    · obtain ⟨K,bk⟩ := b z hz
      have m := bk.self_of_nhds
      rw [hz,norm_zero,mul_zero,norm_le_zero_iff] at m
      rw [hz,mul_zero,m]
    · rw [good hz]; exact div_mul_cancel₀ _ hz

end Disk
end KiwiLean.R406
