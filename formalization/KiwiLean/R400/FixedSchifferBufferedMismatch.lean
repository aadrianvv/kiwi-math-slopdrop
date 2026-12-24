import KiwiLean.R400.FixedSchifferCauchyMatching
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Buffered Cauchy matching for the already chosen exterior motion

The exterior map and the splice must use the same damping constant.
Here the parameter C is fixed by the caller, not chosen afresh.
Compactness supplies actual Cauchy circles in the common open domain.
-/

namespace KiwiLean.R400.FixedSchifferBufferedMismatch

open Complex Metric Set
open FixedSchifferExterior FixedSchifferCollarMatch FixedSchifferCauchyMatching

theorem quadratic_mismatch_all_orders_with_fixed_motion
    {C ε : ℝ} {f v : ℂ→ℂ} {K V : Set ℂ}
    (cp : 0≤C) (ep : 0<ε) (compact : IsCompact K) (vOpen : IsOpen V) (incl : K ⊆ V)
    (af : AnalyticOnNhd ℂ f V) (av : AnalyticOnNhd ℂ v V)
    (legal : ∀ t : ℝ, |t|≤ε → ∀ z∈V, AnalyticAt ℂ f (adjustedMotion C v t z)) :
    ∃ ρ δ D : ℝ, 0<ρ ∧ 0<δ ∧ 0≤D ∧ ∀ t : ℝ, |t|≤δ → ∀ z∈K,
      AnalyticAt ℂ (mismatch C f v t) z ∧
      ∀ n : ℕ, ‖iteratedDeriv n (mismatch C f v t) z‖≤(n.factorial:ℝ)*(D*t^2)/ρ^n := by
  obtain ⟨ρ,ρp,hρ⟩ := compact.exists_cthickening_subset_open vOpen incl
  let U := cthickening ρ K
  have Ucompact : IsCompact U := compact.cthickening
  obtain ⟨d,D,dp,Dp,matching⟩ := actual_quadratic_collar_matching Ucompact
    (af.mono hρ) (av.mono hρ) ep (fun t ht z hz => legal t ht z (hρ hz))
  let δ := min d ε
  refine ⟨ρ,δ,D,ρp,lt_min dp ep,Dp,?_⟩
  intro t ht z hz
  have htd : |t|≤d := ht.trans (min_le_left _ _)
  have hte : |t|≤ε := ht.trans (min_le_right _ _)
  have ana (w : ℂ) (hw : w∈V) : AnalyticAt ℂ (mismatch C f v t) w := by
    have outer : AnalyticAt ℂ (fun u => f (adjustedMotion C v t u)) w :=
      (legal t hte w hw).comp (adjustedMotion_analytic cp (av w hw))
    have inner : AnalyticAt ℂ (innerFamily f v t) w :=
      (af w hw).add (analyticAt_const.mul ((af w hw).deriv.mul (av w hw)))
    exact outer.sub inner
  refine ⟨ana z (incl hz),?_⟩
  intro n
  have closedSub := closedBall_subset_cthickening hz ρ
  have diff : DiffContOnCl ℂ (mismatch C f v t) (ball z ρ) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    exact (ana w (hρ (closedSub (closure_minimal ball_subset_closedBall isClosed_closedBall hw)))).differentiableAt.differentiableWithinAt
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n ρp diff
  intro w hw
  exact (matching t htd w (closedSub (mem_closedBall.mpr (mem_sphere.mp hw).le))).1

end KiwiLean.R400.FixedSchifferBufferedMismatch
