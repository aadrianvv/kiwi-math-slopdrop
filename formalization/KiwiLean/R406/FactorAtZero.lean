import KiwiLean.R406.FactorDivide
import Mathlib.Analysis.Analytic.Order

/-! Remove the finite order at zero while preserving reflection in the real axis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Fold

theorem remove_origin {f : ℂ → ℂ} (d : Differentiable ℂ f) (ne : ∃ a, f a ≠ 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g 0 ≠ 0 ∧
      ∀ z, f z = z^m * g z := by
  have p : analyticOrderAt f 0 ≠ ⊤ := by
    intro top
    have e := (analyticOrderAt_eq_top.mp top).filter_mono
      (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    exact (e.and (Disk.punctured d ne 0)).exists.elim fun _ h => h.2 h.1
  obtain ⟨G,dG,zG,e⟩ := (d.analyticAt 0).analyticOrderAt_ne_top.mp p
  let m := analyticOrderNatAt f 0
  have l : ∀ᶠ z in 𝓝 (0:ℂ), f z = z^m * G z := by simpa [m,smul_eq_mul,EventuallyEq] using e
  let g := Function.update (fun z => f z / z^m) 0 (G 0)
  have gen {z : ℂ} (hz : z ≠ 0) : g z = f z / z^m := Function.update_of_ne hz _ _
  refine ⟨m,g,?_,by simpa [g] using zG,fun z => ?_⟩
  · intro z
    by_cases hz : z = 0
    · subst z
      refine dG.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [l] with y hy
      by_cases ye : y = 0
      · simp [ye,g]
      · rw [gen ye,hy,mul_div_cancel_left₀ _ (pow_ne_zero _ ye)]
    · refine ((d z).div (show DifferentiableAt ℂ (fun y : ℂ => y^m) z by fun_prop) (pow_ne_zero _ hz)
        ).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hz] with y hy using gen hy
  · by_cases hz : z = 0
    · subst z; simpa [g] using l.self_of_nhds
    · rw [gen hz,mul_div_cancel₀ _ (pow_ne_zero _ hz)]

theorem transfer_symmetry {f g P : ℂ → ℂ}
    (c : Continuous g) (d : Differentiable ℂ P) (ne : ∃ z, P z ≠ 0)
    (sf : ∀ z, f (conj z) = conj (f z)) (sp : ∀ z, P (conj z) = conj (P z))
    (e : ∀ z, f z = P z * g z) (z : ℂ) : g (conj z) = conj (g z) := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (((c.comp continuous_conj).tendsto z).mono_left (show 𝓝[≠] z ≤ 𝓝 z from nhdsWithin_le_nhds))
    (((continuous_conj.comp c).tendsto z).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Disk.punctured d ne z] with w hw
  have a := sf w
  rw [e,e,map_mul,sp] at a
  exact mul_left_cancel₀ (by simpa using hw : conj (P w) ≠ 0) a

end Fold
end KiwiLean.R406
