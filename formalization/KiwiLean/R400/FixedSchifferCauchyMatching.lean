import KiwiLean.R400.FixedSchifferCollarMatch
import Mathlib.Analysis.Complex.Liouville

/-!
# The actual collar mismatch is quadratic in every spatial derivative

The already checked uniform value estimate holds on a thicker
compact collar. Every smaller-collar point carries a closed
Cauchy circle of radius ρ in that thicker collar. Cauchy's actual
estimate gives factorial/ρⁿ times the quadratic value bound for
every spatial derivative, rather than assuming high-norm matching.
-/

namespace KiwiLean.R400.FixedSchifferCauchyMatching

open Metric Set Complex
open FixedSchifferExterior FixedSchifferCollarMatch
noncomputable section

def mismatch (C : ℝ) (f v : ℂ→ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  f (adjustedMotion C v t z)-innerFamily f v t z

theorem exists_matched_collar_all_spatial_orders
    {R r ρ : ℝ} {x : ℂ} {f v : ℂ→ℂ} {K U : Set ℂ}
    (rp : 0<R) (rpos : 0<r) (gap : ‖x‖+r<R) (ρpos : 0<ρ)
    (av : AnalyticOnNhd ℂ v (closedExterior R r x))
    (tangent : ∀ z : ℂ, ‖z‖=R → (v z/z).re=0)
    (af : AnalyticOnNhd ℂ f (ball (0:ℂ) R))
    (compact : IsCompact U) (inExterior : U ⊆ exterior R r x)
    (buffer : ∀ z∈K, closedBall z ρ ⊆ U) :
    ∃ C δ D : ℝ, 0<C ∧ 0<δ ∧ 0≤D ∧ ∀ t : ℝ, |t|≤δ →
      MapsTo (adjustedMotion C v t) (exterior R r x) (ball (0:ℂ) R) ∧
      ∀ z∈K, ∀ n : ℕ, ‖iteratedDeriv n (mismatch C f v t) z‖≤(n.factorial:ℝ)*(D*t^2)/ρ^n := by
  obtain ⟨C,δ,D,cp,dp,Dp,matching⟩ :=
    exists_actual_matched_collar rp rpos gap av tangent af compact inExterior
  have inClosed : U ⊆ closedExterior R r x := inExterior.trans
    (inter_subset_inter ball_subset_closedBall (compl_subset_compl.2 ball_subset_closedBall))
  refine ⟨C,δ,D,cp,dp,Dp,?_⟩
  intro t ht
  obtain ⟨maps,hDifference⟩ := matching t ht
  refine ⟨maps,?_⟩
  intro z hz n
  have aDiff : AnalyticOnNhd ℂ (mismatch C f v t) (closedBall z ρ) := by
    intro w hw
    have wU := buffer z hz hw
    have wIn := inExterior wU
    have va := av w (inClosed wU)
    have fa := af w wIn.1
    have outer : AnalyticAt ℂ (fun u => f (adjustedMotion C v t u)) w :=
      (af _ (maps wIn)).comp (adjustedMotion_analytic cp.le va)
    have inner : AnalyticAt ℂ (innerFamily f v t) w :=
      fa.add (analyticAt_const.mul (fa.deriv.mul va))
    exact outer.sub inner
  have diff : DiffContOnCl ℂ (mismatch C f v t) (ball z ρ) := by
    apply DifferentiableOn.diffContOnCl
    apply aDiff.differentiableOn.mono
    exact closure_minimal ball_subset_closedBall isClosed_closedBall
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n ρpos diff
  intro w hw
  have incl : w∈closedBall z ρ := mem_closedBall.mpr (mem_sphere.mp hw).le
  exact (hDifference _ (buffer z hz incl)).1

end
end KiwiLean.R400.FixedSchifferCauchyMatching
