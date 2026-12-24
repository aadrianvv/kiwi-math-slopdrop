import KiwiLean.R400.FixedCoverUnramified

/-!
# An analytic map admitting a continuous section has no branch point there

No left inverse is assumed. The continuous right inverse is analytic off
the base point, by isolated zeros of the derivative, and hence at the
base point by removability. Differentiating the right-inverse identity
then rules out ramification.
-/

namespace KiwiLean.R400.BESectionRegular

open Set Metric Filter Function
open scoped Topology

private theorem regular_nearby {f s : ℂ → ℂ} {x : ℂ}
    (analytic : AnalyticAt ℂ f x) (cont : ContinuousAt s (f x))
    (start : s (f x) = x) (sectionEq : f ∘ s =ᶠ[𝓝 (f x)] id) :
    ∀ᶠ z in 𝓝[≠] x, deriv f z ≠ 0 := by
  refine analytic.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro vanishes
  obtain ⟨r, hr, good⟩ :=
    Metric.eventually_nhds_iff.mp (analytic.eventually_analyticAt.and vanishes)
  have diff : DifferentiableOn ℂ f (ball x r) :=
    fun z hz => (good hz).1.differentiableAt.differentiableWithinAt
  have zero : EqOn (deriv f) 0 (ball x r) := fun _ hz => (good hz).2
  have near : Tendsto s (𝓝 (f x)) (𝓝 x) := by simpa only [start] using cont.tendsto
  obtain ⟨w, ⟨hw, sec⟩, ne⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    ((near.eventually (isOpen_ball.eventually_mem (mem_ball_self hr))).and sectionEq)).and
      (eventually_mem_nhdsWithin (a := f x) (s := {f x}ᶜ))).exists
  have constant : f (s w) = f x := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball x r).isPreconnected diff zero hw (mem_ball_self hr)
  exact ne (sec.symm.trans constant)

private theorem analytic_section_at_regular {f s : ℂ → ℂ} {y : ℂ}
    (analytic : AnalyticAt ℂ f (s y)) (nz : deriv f (s y) ≠ 0)
    (cont : ContinuousAt s y) (sectionEq : f ∘ s =ᶠ[𝓝 y] id) : AnalyticAt ℂ s y := by
  let k := analytic.hasStrictDerivAt.localInverse _ _ _ nz
  have ak : AnalyticAt ℂ k y := by
    have H : AnalyticAt ℂ k (f (s y)) := analytic.analyticAt_localInverse nz
    rwa [show f (s y) = y from sectionEq.eq_of_nhds] at H
  have inv : ∀ᶠ w in 𝓝 (s y), k (f w) = w :=
    HasStrictDerivAt.eventually_left_inverse ..
  apply ak.congr
  filter_upwards [cont.tendsto.eventually inv, sectionEq] with z h1 h2
  change f (s z) = z at h2
  rwa [h2] at h1

theorem analytic_section {f s : ℂ → ℂ} {x : ℂ}
    (analytic : AnalyticAt ℂ f x) (start : s (f x) = x)
    (cont : ∀ᶠ y in 𝓝 (f x), ContinuousAt s y)
    (sectionEq : f ∘ s =ᶠ[𝓝 (f x)] id) : AnalyticAt ℂ s (f x) := by
  have hc := cont.self_of_nhds
  have near : Tendsto s (𝓝 (f x)) (𝓝 x) := by simpa only [start] using hc.tendsto
  have punctured : Tendsto s (𝓝[≠] (f x)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨near.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin,
      sectionEq.filter_mono nhdsWithin_le_nhds] with z ne inv
    intro eq
    exact ne (inv.symm.trans (congrArg f eq))
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
  filter_upwards [punctured.eventually (regular_nearby analytic hc start sectionEq),
    (near.eventually analytic.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    cont.filter_mono nhdsWithin_le_nhds,
    (eventually_eventually_nhds.mpr sectionEq).filter_mono nhdsWithin_le_nhds] with y nz ha hsc right
  exact (analytic_section_at_regular ha nz hsc right).differentiableAt

theorem deriv_ne_zero_of_section {f s : ℂ → ℂ} {x : ℂ}
    (analytic : AnalyticAt ℂ f x) (start : s (f x) = x)
    (cont : ∀ᶠ y in 𝓝 (f x), ContinuousAt s y)
    (sectionEq : f ∘ s =ᶠ[𝓝 (f x)] id) : deriv f x ≠ 0 := by
  have hs := analytic_section analytic start cont sectionEq
  have hf : DifferentiableAt ℂ f (s (f x)) := by rw [start]; exact analytic.differentiableAt
  have one := sectionEq.deriv_eq
  rw [deriv_comp _ hf hs.differentiableAt, start, deriv_id] at one
  intro zero
  rw [zero, zero_mul] at one
  exact zero_ne_one one

end KiwiLean.R400.BESectionRegular
