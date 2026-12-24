import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.IsLocalHomeomorph

/-!
# An analytic comparison covering has no unmarked critical points

A local homeomorphism cannot have identically zero derivative near its
basepoint. The isolated-zeros theorem then gives analytic inverse branches
off that point. The given continuous local inverse is analytic there too
by removability, and the chain rule rules out a critical point.
-/

namespace KiwiLean.R400.FixedCoverUnramified

open Metric Set Filter Function
open scoped Topology

private theorem eventually_regular (e : OpenPartialHomeomorph ℂ ℂ) {x : ℂ}
    (hx : x ∈ e.source) (ha : AnalyticAt ℂ e x) :
    ∀ᶠ z in 𝓝[≠] x, deriv e z ≠ 0 := by
  refine ha.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro vanishes
  obtain ⟨r, hr, good⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and (vanishes.and (e.open_source.eventually_mem hx)))
  have diff : DifferentiableOn ℂ e (ball x r) :=
    fun z hz => (good hz).1.differentiableAt.differentiableWithinAt
  have zero : EqOn (deriv e) 0 (ball x r) := fun _ hz => (good hz).2.1
  obtain ⟨z, hz, ne⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (isOpen_ball.eventually_mem (mem_ball_self (x := x) hr))).and
      (eventually_mem_nhdsWithin (a := x) (s := {x}ᶜ))).exists
  have constant : e z = e x := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball x r).isPreconnected diff zero hz (mem_ball_self hr)
  exact ne (e.injOn (good hz).2.2 hx constant)

private theorem analytic_inverse_at_regular (e : OpenPartialHomeomorph ℂ ℂ) {y : ℂ}
    (hy : y ∈ e.target) (ha : AnalyticAt ℂ e (e.symm y))
    (nz : deriv e (e.symm y) ≠ 0) : AnalyticAt ℂ e.symm y := by
  let k := ha.hasStrictDerivAt.localInverse _ _ _ nz
  have analytic : AnalyticAt ℂ k y := by
    have H : AnalyticAt ℂ k (e (e.symm y)) := ha.analyticAt_localInverse nz
    rwa [e.right_inv hy] at H
  have inv : ∀ᶠ w in 𝓝 (e.symm y), k (e w) = w :=
    HasStrictDerivAt.eventually_left_inverse ..
  apply analytic.congr
  filter_upwards [(e.continuousAt_symm hy).tendsto.eventually inv,
    e.eventually_right_inverse hy] with z h1 h2
  rwa [h2] at h1

theorem inverse_analytic_at (e : OpenPartialHomeomorph ℂ ℂ) {x : ℂ}
    (hx : x ∈ e.source) (ha : AnalyticAt ℂ e x) : AnalyticAt ℂ e.symm (e x) := by
  have hy := e.map_source hx
  have cont := e.continuousAt_symm hy
  have punctured : Tendsto e.symm (𝓝[≠] (e x)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := cont.tendsto
      rw [e.left_inv hx] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin,
        (e.eventually_right_inverse hy).filter_mono nhdsWithin_le_nhds] with z ne inv
      intro eq
      exact ne (inv.symm.trans (congrArg e eq))
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ cont
  filter_upwards [punctured.eventually (eventually_regular e hx ha),
    punctured.eventually (ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds),
    (e.open_target.eventually_mem hy).filter_mono nhdsWithin_le_nhds] with z nz ha' hz
  exact (analytic_inverse_at_regular e hz ha' nz).differentiableAt

/-- This particular derivative hypothesis in the fixed comparison
is a consequence of the actual topological covering property. -/
theorem deriv_ne_zero_of_local_homeomorph {h : ℂ → ℂ} {s : Set ℂ} {z : ℂ}
    (topological : IsLocalHomeomorphOn h s) (hz : z ∈ s) (ha : AnalyticAt ℂ h z) :
    deriv h z ≠ 0 := by
  obtain ⟨e, he, rfl⟩ := topological z hz
  have hg := inverse_analytic_at e he ha
  have inv : e.symm ∘ e =ᶠ[𝓝 z] id := e.eventually_left_inverse he
  have one := inv.deriv_eq
  rw [deriv_comp _ hg.differentiableAt ha.differentiableAt, deriv_id] at one
  intro zero
  rw [zero, mul_zero] at one
  exact zero_ne_one one

end KiwiLean.R400.FixedCoverUnramified
